# main-thread-deep

A `rust.main-thread` program that recurses deeper than the 8 MiB stack the OS
gives the process's main thread. The main thread switches to a stack of
`rust.stack-mb` (1024 MiB by default) before it runs the program, so the
recursion ends; when it runs past that stack too, the program says so on the
standard error and exits with 1.
