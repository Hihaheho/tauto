# `tauto proof-status`.

proof-status-usage = usage: { $usage }
proof-status-counts = { $files ->
        [one] 1 file
       *[other] { $files } files
    }: { $ok } ok, { $incomplete } incomplete ({ $holes ->
        [one] 1 hole
       *[other] { $holes } holes
    }), { $failed } failed, { $skipped } skipped
proof-status-none = none
proof-status-axioms = axioms used: { $axioms }
proof-status-externs = extern functions: { $externs }
proof-status-unread = did not read: { $file }
proof-status-no-files = no .taut file under the path: nothing is proved
proof-status-breach-failed = { $failed } failed
proof-status-breach-unread = { $unread ->
        [one] 1 file
       *[other] { $unread } files
    } not read
proof-status-breach-axioms = --strict: axioms used: { $axioms }
proof-status-breach-incomplete = --strict: { $holes ->
        [one] 1 hole
       *[other] { $holes } holes
    } left
proof-status-breach-skipped = --strict: { $skipped } skipped
