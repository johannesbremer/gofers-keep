//! `keep` at a console of Windows, for the tests that need one. The
//! console is one that the test holds the other end of, as a terminal
//! program does (a pseudo-console): it types by writing there and sees
//! the screen by reading there.
//!
//! What is read there is not what `keep` wrote, byte for byte. Windows
//! keeps the console's screen itself and sends what it takes to show it:
//! the text, and between it the sequences that move the cursor and set
//! colours. The sequences are left out here, and the tests look for
//! words, not for whole lines.

use core::ffi::c_void;
use core::ptr::{null, null_mut};
use std::os::windows::ffi::OsStrExt;
use std::time::{Duration, Instant};
use windows_sys::Win32::Foundation::{CloseHandle, HANDLE, INVALID_HANDLE_VALUE, WAIT_OBJECT_0};
use windows_sys::Win32::Storage::FileSystem::{ReadFile, WriteFile};
use windows_sys::Win32::System::Console::{
    COORD, ClosePseudoConsole, CreatePseudoConsole, HPCON, ResizePseudoConsole,
};
use windows_sys::Win32::System::Pipes::{CreatePipe, PeekNamedPipe};
use windows_sys::Win32::System::Threading::{
    CREATE_UNICODE_ENVIRONMENT, CreateProcessW, DeleteProcThreadAttributeList,
    EXTENDED_STARTUPINFO_PRESENT, GetExitCodeProcess, InitializeProcThreadAttributeList,
    PROC_THREAD_ATTRIBUTE_PSEUDOCONSOLE, PROCESS_INFORMATION, STARTF_USESTDHANDLES, STARTUPINFOEXW,
    UpdateProcThreadAttribute, WaitForSingleObject,
};

/// Where the text that comes from the console is, between its sequences.
#[derive(Clone, Copy, PartialEq)]
enum In {
    Text,
    /// After the escape character.
    Escape,
    /// In a sequence that ends with a letter.
    Control,
    /// In one that ends with a bell, or with an escape and a backslash.
    Title,
    TitleEscape,
}

/// `keep` at a console.
pub struct AtTerminal {
    console: HPCON,
    keys: HANDLE,
    shown: HANDLE,
    process: HANDLE,
    within: In,
    /// What was on the screen and has not been looked at yet, without
    /// the sequences.
    pub screen: String,
    /// The last of what the console sent, as it sent it.
    sent: Vec<u8>,
}

/// One word of a command line, as Windows takes a line apart.
fn word(arg: &str) -> String {
    assert!(!arg.contains('"') && !arg.ends_with('\\'), "{arg:?}");
    format!("\"{arg}\"")
}

impl AtTerminal {
    /// Start `keep` with `args` at a console of `rows` by `columns`.
    pub fn start(args: &[&str], rows: u16, columns: u16) -> AtTerminal {
        AtTerminal::start_with(args, &[], rows, columns)
    }

    /// The same, with more variables in `keep`'s environment.
    pub fn start_with(args: &[&str], env: &[(&str, &str)], rows: u16, columns: u16) -> AtTerminal {
        let wide = |text: &std::ffi::OsStr| -> Vec<u16> { text.encode_wide().collect() };
        let mut line: Vec<u16> = Vec::new();
        for arg in [env!("CARGO_BIN_EXE_keep")].iter().chain(args) {
            line.extend(wide(word(arg).as_ref()));
            line.push(b' ' as u16);
        }
        line.push(0);
        // The environment: this test's, and the variables that were asked
        // for, each `NAME=VALUE` with a zero after it, and one more zero.
        let mut block: Vec<u16> = Vec::new();
        for (name, value) in std::env::vars_os() {
            if env.iter().any(|(n, _)| name.eq_ignore_ascii_case(n)) {
                continue;
            }
            block.extend(wide(&name));
            block.push(b'=' as u16);
            block.extend(wide(&value));
            block.push(0);
        }
        for (name, value) in env {
            block.extend(wide(format!("{name}={value}").as_ref()));
            block.push(0);
        }
        block.push(0);
        unsafe {
            let (mut keys_end, mut keys, mut shown, mut shown_end) =
                (null_mut(), null_mut(), null_mut(), null_mut());
            assert_ne!(CreatePipe(&mut keys_end, &mut keys, null(), 0), 0);
            assert_ne!(CreatePipe(&mut shown, &mut shown_end, null(), 0), 0);
            let size = COORD {
                X: columns as i16,
                Y: rows as i16,
            };
            let mut console: HPCON = 0;
            let made = CreatePseudoConsole(size, keys_end, shown_end, 0, &mut console);
            assert_eq!(made, 0, "no pseudo-console");
            CloseHandle(keys_end);
            CloseHandle(shown_end);
            // The program is told its console in a list of one entry.
            let mut room = 0usize;
            InitializeProcThreadAttributeList(null_mut(), 1, 0, &mut room);
            let mut list = vec![0u64; room.div_ceil(8)];
            let entries = list.as_mut_ptr().cast();
            assert_ne!(
                InitializeProcThreadAttributeList(entries, 1, 0, &mut room),
                0
            );
            assert_ne!(
                UpdateProcThreadAttribute(
                    entries,
                    0,
                    PROC_THREAD_ATTRIBUTE_PSEUDOCONSOLE as usize,
                    console as *const c_void,
                    core::mem::size_of::<HPCON>(),
                    null_mut(),
                    null(),
                ),
                0
            );
            let mut start: STARTUPINFOEXW = core::mem::zeroed();
            start.StartupInfo.cb = core::mem::size_of::<STARTUPINFOEXW>() as u32;
            start.lpAttributeList = entries;
            // No standard streams of this test's: then they are the
            // console.
            start.StartupInfo.dwFlags = STARTF_USESTDHANDLES;
            start.StartupInfo.hStdInput = INVALID_HANDLE_VALUE;
            start.StartupInfo.hStdOutput = INVALID_HANDLE_VALUE;
            start.StartupInfo.hStdError = INVALID_HANDLE_VALUE;
            let mut started: PROCESS_INFORMATION = core::mem::zeroed();
            let made = CreateProcessW(
                null(),
                line.as_mut_ptr(),
                null(),
                null(),
                0,
                EXTENDED_STARTUPINFO_PRESENT | CREATE_UNICODE_ENVIRONMENT,
                block.as_ptr().cast(),
                null(),
                &start.StartupInfo,
                &mut started,
            );
            assert_ne!(made, 0, "keep did not start at the console");
            DeleteProcThreadAttributeList(entries);
            CloseHandle(started.hThread);
            AtTerminal {
                console,
                keys,
                shown,
                process: started.hProcess,
                within: In::Text,
                screen: String::new(),
                sent: Vec::new(),
            }
        }
    }

    pub fn type_keys(&self, keys: &str) {
        let mut written = 0;
        let done = unsafe {
            WriteFile(
                self.keys,
                keys.as_ptr(),
                keys.len() as u32,
                &mut written,
                null_mut(),
            )
        };
        assert!(done != 0 && written as usize == keys.len());
    }

    /// The console's window gets another size.
    pub fn resize(&self, rows: u16, columns: u16) {
        let size = COORD {
            X: columns as i16,
            Y: rows as i16,
        };
        assert_eq!(unsafe { ResizePseudoConsole(self.console, size) }, 0);
    }

    /// Read the screen for up to `ms` milliseconds. Returns whether
    /// something came.
    pub fn look(&mut self, ms: i32) -> bool {
        let start = Instant::now();
        loop {
            let mut there = 0;
            let asked = unsafe {
                PeekNamedPipe(
                    self.shown,
                    null_mut(),
                    0,
                    null_mut(),
                    &mut there,
                    null_mut(),
                )
            };
            if asked == 0 {
                return false;
            }
            if there > 0 {
                break;
            }
            if start.elapsed() >= Duration::from_millis(ms.max(0) as u64) {
                return false;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        let mut bytes = [0u8; 4096];
        let mut n = 0;
        let read = unsafe {
            ReadFile(
                self.shown,
                bytes.as_mut_ptr(),
                bytes.len() as u32,
                &mut n,
                null_mut(),
            )
        };
        if read == 0 || n == 0 {
            return false;
        }
        self.sent.extend(&bytes[..n as usize]);
        let more = self.sent.len().saturating_sub(4096);
        self.sent.drain(..more);
        let mut text = Vec::new();
        for &byte in &bytes[..n as usize] {
            self.within = match (self.within, byte) {
                (In::Text, 0x1B) => In::Escape,
                (In::Text, _) => {
                    text.push(byte);
                    In::Text
                }
                (In::Escape, b'[') => In::Control,
                (In::Escape, b']') => In::Title,
                (In::Escape, _) => In::Text,
                (In::Control, 0x40..=0x7E) => In::Text,
                (In::Control, _) => In::Control,
                (In::Title, 0x07) => In::Text,
                (In::Title, 0x1B) => In::TitleEscape,
                (In::Title, _) => In::Title,
                (In::TitleEscape, _) => In::Text,
            };
        }
        self.screen.push_str(&String::from_utf8_lossy(&text));
        true
    }

    /// The last of what the console sent, with its sequences, for a
    /// report of what went wrong.
    pub fn sent(&self) -> String {
        format!(
            "The console sent: {:?}",
            String::from_utf8_lossy(&self.sent)
        )
    }

    /// Wait until `text` is on the screen, and give what came up to its
    /// end. What follows it stays for the next look.
    pub fn until(&mut self, text: &str) -> String {
        let start = Instant::now();
        loop {
            if let Some(at) = self.screen.find(text) {
                let rest = self.screen.split_off(at + text.len());
                return std::mem::replace(&mut self.screen, rest);
            }
            assert!(
                start.elapsed() < Duration::from_secs(120),
                "{text:?} did not come. On the screen: {:?}\n{}",
                self.screen,
                self.sent()
            );
            self.look(1000);
        }
    }

    /// Wait for `keep` to end: its exit status.
    pub fn end(&mut self) -> Option<i32> {
        let start = Instant::now();
        loop {
            if unsafe { WaitForSingleObject(self.process, 0) } == WAIT_OBJECT_0 {
                let mut status = 0;
                assert_ne!(unsafe { GetExitCodeProcess(self.process, &mut status) }, 0);
                return Some(status as i32);
            }
            assert!(
                start.elapsed() < Duration::from_secs(120),
                "keep did not end. On the screen: {:?}",
                self.screen
            );
            self.look(100);
        }
    }
}

impl Drop for AtTerminal {
    fn drop(&mut self) {
        unsafe {
            ClosePseudoConsole(self.console);
            CloseHandle(self.keys);
            CloseHandle(self.shown);
            CloseHandle(self.process);
        }
    }
}
