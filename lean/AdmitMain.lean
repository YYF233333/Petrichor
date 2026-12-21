import Admit

/-- `admit <in.e>=<out> ...` writes to `<out>` the artifact that `admit` gives
each Core-E file, as the extension makes it in its process. -/
def main (args : List String) : IO UInt32 := do
  let mut failed : UInt32 := 0
  for arg in args do
    match arg.splitOn "=" with
    | [src, dst] =>
      match admit (← IO.FS.readBinFile src) with
      | .error e => IO.eprintln s!"{src}: {e}"; failed := failed + 1
      | .ok bytes => IO.FS.writeBinFile dst bytes
    | _ => IO.eprintln s!"{arg}: not <in.e>=<out>"; failed := failed + 1
  return failed
