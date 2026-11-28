# `tauto proof-status`.

proof-status-usage = 使い方: { $usage }
proof-status-counts = ファイル { $files } 件: 完了 { $ok }、未完成 { $incomplete }（穴 { $holes } 個）、失敗 { $failed }、スキップ { $skipped }
proof-status-none = なし
proof-status-axioms = 使った公理: { $axioms }
proof-status-externs = extern 関数: { $externs }
proof-status-unread = 読めなかった: { $file }
proof-status-no-files = パスの下に .taut ファイルがない: 何も証明していない
proof-status-breach-failed = 失敗 { $failed }
proof-status-breach-unread = 読めなかったファイル { $unread } 件
proof-status-breach-axioms = --strict: 公理を使っている: { $axioms }
proof-status-breach-incomplete = --strict: 穴が { $holes } 個残っている
proof-status-breach-skipped = --strict: スキップ { $skipped }
