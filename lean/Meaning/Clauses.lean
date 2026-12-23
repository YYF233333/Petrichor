/-
The tie between docs/spec and the definitions of this library, checked by the build.

- Every definition and constructor cites the clauses it states in its doc comment: `§` and
  the address that tests/cases/index.py gives. The comment of a type covers its constructors.
- A check of the verifier names its clause as `§"..."` (`Meaning.Rules`).
- `readAs` has the fingerprint of each cited clause as it read when its definitions were
  written. tests/cases/rules.txt has the fingerprint as it reads now, which index.py holds
  to the text.

So when a text changes, the build fails and names the definitions to read again. Whoever has
read them against the new text writes the new fingerprint, one line for each clause.
index.py --accept does not do that: it says that the cases were worked out again.
-/
import Meaning.Hand
import Meaning.Run
import Meaning.Verify

namespace Meaning.Clauses
open Lean Elab Command

def readAs : List (String × String) := [
  ("1.2.3a", "75b27d8f5e75"), ("1.3.1a", "c7451a210229"), ("1.3.2a", "ec0e030075f3"),
  ("1.3.2b", "9546ea3a3027"), ("1.3.2c", "794aa430c5e8"), ("1.3.2d", "52aec6b744db"),
  ("1.3.2e", "cf9c20779054"), ("1.4.1", "fe20e238fb3a"), ("1.4.1.2a", "e9365c09dc85"),
  ("1.4.1.3", "592ee9f59077"), ("1.4.1.3a", "5f94258d7402"), ("1.4.1.4", "a13b2057d6b8"),
  ("1.4.1.4c", "c4aabeb7e9e8"), ("1.4.2", "7b6eb022b260"), ("1.4.2a", "b44992fd7d05"),
  ("1.4.2b", "c92c06133ba0"), ("1.4.2e", "59a4024e4f7f"), ("1.5", "3a75b61a23cf"),
  ("1.5a", "c4964d3844ac"), ("2.1.1.1", "efbf75e002fa"), ("2.1.1.2", "c2366bc30800"),
  ("2.1.1.3", "bc05bd800da5"), ("2.1.1.4", "cc7acc77e709"), ("2.1.2.1", "bdca84179c8b"),
  ("2.1.2.2", "8f7f4063a928"), ("2.1.2.4", "2b2b7fa05f91"), ("2.2.1", "3a6f27758956"),
  ("2.2.2", "594faf78d22f"), ("2.2.2a", "89f21d4b9acd"), ("2.2.2b", "5b51f6ae0bd9"),
  ("2.2.3", "6e2b54034e4f"), ("2.2.3a", "d9503239dce3"), ("2.2.3a1", "dfe5736eb605"),
  ("2.2.3a2", "5cb0424359dc"), ("2.2.3a4", "f9233ee35460"), ("2.2.3a6", "b3853e58ccbf"),
  ("2.2.3a7", "23dc39a2c1fb"), ("2.2.3b", "258a0cafec76"), ("2.2.3c", "c1e19e6c223b"),
  ("2.3.1", "d6164a758444"), ("2.3.2", "50594ea071aa"), ("2.3.3a", "10cf4546471f"),
  ("2.3.3b", "5475bf1636b0"), ("2.3.3c", "6942daabfbf5"), ("2.3.4", "582b4fc11e6d"),
  ("2.3.5a2", "927c3ed9cb1a"), ("2.3.5b", "4e45d4a50ac6"), ("2.3.5d", "bf8af77df088"),
  ("2.4.1a", "64379844c130"), ("2.4.1b", "3348d9d86446"), ("2.4.1c", "9b29aaa3952e"),
  ("2.4.2", "a6e8f923e3d5"), ("2.4.3", "646fb90a67df"), ("2.4.4", "63aa27a8c211"),
  ("2.5", "da53dc0778d1"), ("2.5g", "9a7d60cc7438"), ("2.5h", "f9948c71cae4"),
  ("2.5i", "af584f707eb6"), ("2.6.1a", "bba3ea551175"), ("2.6.1b", "c7a86da6813e"),
  ("2.6.1c", "0fa00dddc060"), ("2.6.1g1", "15edc07658de"), ("2.6.1g2", "439c89b5dae2"),
  ("2.6.1g3", "80290a52edd2"), ("2.6.3.2", "c3cdf906a2f0"), ("2.6.3.2a", "2c098bfb2d11"),
  ("2.6.3.3a", "35fb946be218"), ("2.6.3.3b", "5ed4d0422a2a"), ("2.6.3.3c", "cc1f631609f6"),
  ("2.7.2.1a", "9f388a5eabdb"), ("3.1.1", "a75873a30134"), ("3.1.1.1", "de4624bf6036"),
  ("3.1.1.2a", "96a0fc8da2ee"), ("3.1.1.2c", "283f4b8fc18c"), ("3.1.1.3a", "0ef0853f5881"),
  ("3.1.1.3b", "cec6c7735686"), ("3.1.1.5", "378599fe0d55"), ("3.2.1", "885e8b46764a"),
  ("3.2.1a", "22c05eff42ce"), ("3.2.1b", "13a3848e214e"), ("3.2.1c", "7b1ad259c17e"),
  ("3.2.1d", "6dc5106560b1"), ("3.2.1g1", "e4e34ef8cd49"), ("3.2.1h", "30ebca3d81ce"),
  ("3.2.1h1", "855044d0d014"), ("3.2.1i", "5417ed71881a"), ("3.2.2a", "a01a21a58af7"),
  ("3.2.2c", "53bb6baf9e9d"), ("3.2.2d", "bfc9a0d2f8ac"), ("3.2.2f", "cc96815f4ffa"),
  ("3.2.2g", "60794044c063"), ("3.2.3", "e2718d6c25a6"), ("3.2.3.1", "cd13d8eca753"),
  ("3.2.3.2", "e494669c0ad8"), ("3.2.3.3a", "20ef42ab5c5a"), ("3.2.3.3b", "e4e92e118a63"),
  ("3.2.3.3c", "8b513140dd15"), ("3.2.3.6", "d67ebc3a9200"), ("3.2.4a", "73096cdee279"),
  ("3.2.4b", "cffd0be87cbd"), ("3.2.4h", "f459a6ced6cc"), ("3.3.1a", "1a49aa414bba"), ("3.3.2b", "b1a1834994b0"),
  ("3.5.1a", "0076f2f021f0"), ("3.5.1c", "806f76875ac9"), ("3.5.1d", "b5e8a3e74d4f"),
  ("3.5.1e1", "2f6942deb974"), ("3.5.1e2", "b0c26cf1ce3f"), ("3.5.1e3", "439f725bac09"),
  ("3.5.1e5", "fc7354a55e6d"), ("3.5.2.2", "25ac7ab8d40a"), ("3.5.2.2a", "33eaa1f1d93b"),
  ("3.5.2.2b", "45ea69380540"), ("3.5.2.2c", "8058147b62d8"), ("3.5.2.2d", "7324f56760d9"),
  ("3.5.3b", "d891c278b57d"), ("3.5.3c", "70c3e48aee67"), ("3.5.5.1", "bd22453edbe3"),
  ("3.5.5.2", "e1098d25d37a"), ("3.5.5.3", "ceb1fe2d60f9"), ("3.6.3.1", "8ea5de0f2b85"),
  ("3.6.3.2", "be1639cc7cab"), ("3.6.3.3", "35c7868aef0b"), ("3.6.3.3a", "43424d04d5f2"),
  ("3.6.3.3b", "25c1e8b4858d"), ("3.7.1.1", "10d8afd5b979"), ("4.1.1.1", "900eb390b2fe"),
  ("4.1.1.1a", "362b0a1b3b61"), ("4.1.1.1b", "cd3497be0f26"), ("4.1.1.1c", "3eada789ac1d"),
  ("4.1.1.1d", "5ee32bd15547"), ("4.1.1.2a", "1b4b00db04b9"), ("4.1.2.1", "310ac893d2b8"),
  ("4.1.2.2", "6d77ac8ecae0"), ("4.1.2.3", "1396e4bf7caf"), ("4.1.3.1", "0e41963ed7a9"),
  ("4.1.3.1a", "8b75f06b32ba"), ("4.1.3.1b", "692b8a5e7c32"), ("4.1.3.1c", "9f171fbba497"),
  ("4.1.3.1d", "9a8b3247184b"), ("4.1.3.2a", "27dbfc7dcf0d"), ("4.1.3.2b", "8c06ccf8d6fe"),
  ("4.1.3.2b1", "fa796d899dbe"), ("4.1.3.2b2", "c67d835a4916"), ("4.1.3.2b3", "ac60558199b7"),
  ("4.2.1a", "be3897fb8aa4"), ("4.2.1b", "5b66bad14746"), ("4.2.1c", "1d22fc10d5a8"),
  ("4.2.1d", "15558da42992"), ("4.2.2.1", "4ea5667d68bd"), ("4.2.2.2b", "a5bb77cddddf"),
  ("4.3.1.1a", "139023182154"), ("4.3.1.1b", "aca060bb6897"), ("4.3.1.2a", "8ec340d7cf6a"),
  ("4.3.1.2b", "8db9f43f534d"), ("4.3.1.2d", "621260989c0e"), ("4.3.1.3", "93b5bd773e30"),
  ("4.3.1.4", "2811c18ebdaf"), ("4.3.2.1", "70561adbfe41"), ("4.3.2.2", "7a8c9d71a8e5"),
  ("4.3.2.2a", "11a4dd3a4f89"), ("4.3.2.2b", "8ae015f12110"), ("4.3.2.2c", "dcc6b646caec"),
  ("4.3.2.2d", "25667c865e52"), ("4.3.2.3a", "4b34caf0f6dd"), ("4.3.2.3b", "924acffbde2d"),
  ("4.3.2.3c", "8ab65a35f7ce"), ("4.4.1a", "35984d50de1b"), ("4.4.1b", "5df4bcde7d57"),
  ("4.4.1d", "afec5f12aba2"), ("4.4.1e", "6dbd3645456b"), ("4.4.2", "0f08f09def0a"),
  ("4.4.2a", "ab1bbbe20c1a"), ("4.4.2b", "51f795759ab5"), ("4.4.2c", "9e4140bdff97"),
  ("4.4.2d", "effee499035c"), ("4.4.2e", "4219dfa46993"), ("4.4.2f", "42f48543e5fa"),
  ("4.4.2h", "450b41b93322"), ("4.4.3", "372f56a9376c"), ("4.4.3.1", "a77769aede3b"),
  ("4.4.3.2", "25522bd74fae"), ("4.4.4.1a", "6879d2120fd4"), ("4.4.4.1b", "24d0be3dd384"),
  ("4.4.4.2a", "35784035dfc9"), ("4.4.4.2b", "fa8b2157c9b7"), ("4.4.4.2c", "af33fb6d4d43"),
  ("4.5.1a", "277da250415a"), ("4.5.1b", "b0d65b21ee77"), ("4.5.1c", "1320bc78116f"),
  ("4.5.1d", "50c2808ee38d"), ("4.5.1e", "4bc3b6676500"), ("4.5.1e1", "1a04ab308f49"),
  ("4.5.1e2", "e6b53ffceb8d"), ("4.5.1e3", "9fa6aa442c3e"), ("4.5.1f2", "35ae1e2913a2"),
  ("4.5.1f3", "7ffb0a3bb8dc"), ("5.1.1", "047825fabf1d"), ("5.1.1.1", "9c210a3c7371"),
  ("5.1.1.2", "ead21c861b54"), ("5.1.1.3", "fc7e510277ee"), ("5.1.2.1", "4f39d31eae72"),
  ("5.1.2.2", "4c09f15edada"), ("5.1.2.2a", "dd5d9d71e9ee"), ("5.1.2.2b1", "3cc59d16a617"),
  ("5.1.2.2b2", "01bef2649e67"), ("5.1.2.2c", "e0502691e79a"), ("5.1.2.2d1", "f47d100c245d"),
  ("5.1.2.2d2", "644926c991aa"), ("5.1.2.2d2a", "4513b83f4d44"), ("5.1.2.2d3", "88d6e10fd646"),
  ("5.2.1a", "35246d15db95"), ("5.2.1a1", "ba54b9fce657"), ("5.2.1a2", "c06f5176f08d"),
  ("5.2.1a3", "c0e0f6a8ed33"), ("5.2.1b", "e81874be8d21"), ("5.2.2", "c904e35b7480"),
  ("5.2.2.1", "f9cf97574264"), ("5.2.2.1a", "5f34f8ff1d87"), ("5.2.2.1b", "1a303b1c837b"),
  ("5.2.2.1d1", "9e711a3ac10b"), ("5.2.2.2", "a83d934b9f07"), ("6.1.2.1a1", "c5e6116c35e5"),
  ("6.1.2.2", "37270c5514ae"), ("6.1.2.2e", "cb9b9f442830"), ("6.2.1", "a3fd57ce40b3"),
  ("6.2.1a", "f96072f78279"), ("6.2.1b", "f891c1cf9def"), ("6.3.2.1", "96a8f337b1cd"),
  ("6.3.2.1c", "25874653a3c7"), ("6.4.2", "e9cb0a9bfe0f"), ("6.4.2a", "b04161be5898"),
  ("6.4.2b", "c608139d4816"), ("6.4.2c", "799419bccd0e"), ("6.4.2d", "419615eb37e7"),
  ("6.4.2e", "9528c2ed2b03")]

/-- The sections that the slice needs. -/
def scope : List String :=
  ["1.3.2", "1.4.2", "2.1.2", "2.2.3", "2.3", "3.1.1", "3.2.1", "3.2.3", "3.3.1", "3.5.1", "3.5.2.2", "3.5.3", "3.5.5",
   "3.6.3.3", "3.7.1.1", "4.1", "4.2.1", "4.2.2", "4.3", "4.4.1", "4.4.2", "4.4.4", "4.5.1", "5.1", "5.2", "6.4.2"]

/-- What is in these sections and not in the slice, by address with all below it. -/
def outside : List (String × String) := [
  ("1.3.2f", "words, which the parser has read"), ("1.3.2g", "words, which the parser has read"),
  ("1.3.2h", "words, which the parser has read"),
  ("1.4.2c", "node paths"), ("1.4.2f", "type arguments"),
  ("2.1.2.3", "methods of structs"),
  ("2.2.3a3", "vectors and other values of the engine"), ("2.2.3a5", "enums"),
  ("2.3.5a1", "`is` and `as`"), ("2.3.5a3", "classes as values"), ("2.3.5c", "autoloads"), ("2.3.6", "type parameters"), ("2.3.7", "aliases"),
  ("3.1.1.2b", "enums"), ("3.1.1.3c", "type parameters"), ("3.1.1.3d", "type parameters"), ("3.1.1.4", "Result"),
  ("3.2.1e", "operands used item by item"), ("3.2.1f", "`a if c else b`"), ("3.2.1g2", "`Some(e)`"),
  ("3.2.1g3", "Result"),
  ("3.2.1h2", "lambdas"), ("3.2.3.4", "literals with objects of several classes"), ("3.2.3.5", "tasks and functions"),
  ("3.3.1b", "function values"), ("3.3.1c", "function values"), ("3.3.1d", "function values"),
  ("3.5.1b", "vectors"), ("3.5.1e4", "`in`"), ("3.5.3a", "constants"),
  ("3.5.3c", "functions but for `print`"),
  ("1.4.2d", "words, which the parser has read"), ("4.1.1.1b1", "parameters that can be left out"),
  ("4.1.2.4a", "destructors"), ("4.1.1.1b2", "methods of `T?`"), ("4.1.1.2b", "`e?`"), ("4.1.1.3", "`assert`"), ("4.1.2.3", "batches that yield"),
  ("4.2.2.1a", "`free`"), ("4.2.2.2a", "scripts put on an object"), ("4.2.2.2c", "notifications"),
  ("4.3.1.1c", "conditions and loops, but for first values"), ("4.3.1.1d", "`match` and `for`"), ("4.3.1.2c", "`for`"),
  ("4.3.1.2e", "tasks"), ("4.4.1c", "vectors"), ("4.4.2g", "tasks, signals, functions"),
  ("4.5.1f1", "callbacks"),
  ("5.1.2.2b3", "scenes"), ("5.1.2.2d2b", "scenes"), ("5.1.2.2d4", "scenes"),
  ("5.2.2.1c", "tasks"), ("5.2.2.1d2", "tasks"), ("5.2.2.3", "threads")]

/-- The addresses after each `§`. -/
def citations (doc : String) : List String :=
  (doc.splitOn "§").tail.map fun s =>
    let address := String.ofList (s.toList.takeWhile fun c => c.isDigit || c == '.' || c.isLower)
    String.ofList (address.toList.reverse.dropWhile (· == '.')).reverse

/-- `b` is `a` or something in it: 4.3.2.2c is in 4.3.2.2, 4.3.21 is not in 4.3.2. -/
def covers (a b : String) : Bool :=
  a == b || (b.startsWith a && match (b.toList.drop a.length).head? with
    | some '.' => true
    | some c => c.isAlpha || (a.toList.getLast?.any (·.isAlpha)) && c.isDigit
    | none => true)

def modules : List Lean.Name := [`Meaning.Tree, `Meaning.Source, `Meaning.Slice, `Meaning.Program,
  `Meaning.Hand, `Meaning.World, `Meaning.Value, `Meaning.Act, `Meaning.Method, `Meaning.Run, `Meaning.Verify]

/-- The definitions, types and constructors that someone wrote in the modules, with what each
one's comment cites. -/
def written (env : Environment) : CommandElabM (List (Lean.Name × List String)) := do
  let mut found := []
  for (name, data) in env.header.moduleNames.zip env.header.moduleData do
    if modules.contains name then
      for n in data.constNames do
        let ours := (env.find? n).any fun
          | .defnInfo _ | .inductInfo _ | .ctorInfo _ => true
          | _ => false
        let derived := n.isInternalDetail || env.isProjectionFn n || isAuxRecursor env n || isNoConfusion env n
          || n.components.any (·.toString.startsWith "inst")
        if ours && !derived && (← findDeclarationRanges? n).isSome then
          found := (n, citations ((← findDocString? env n).getD "")) :: found
  return found.reverse

/-- A constructor is covered by the comment of its type, and a type by those of all its
constructors. -/
def covered (env : Environment) (all : List (Lean.Name × List String)) (n : Lean.Name) : Bool :=
  let cites (n : Lean.Name) := (all.lookup n).any (!·.isEmpty)
  cites n || match env.find? n with
    | some (.ctorInfo c) => cites c.induct
    | some (.inductInfo i) => i.ctors.all cites
    | _ => false

/-- Fails the build where the tie is broken, and lists the clauses of the slice that nothing
cites. That one is cited does not say that all of it is stated: what is not ends in
`Out.later` or in the breach `later`. -/
def check : CommandElabM Unit := do
  let env ← getEnv
  let all ← written env
  let cited := all.flatMap (fun (n, as) => as.map ((·, n)))
    ++ (named.getState env).toList.map ((·, `Meaning.Verify))
  let by_ (a : String) := ", ".intercalate ((cited.filter (·.1 == a)).map (·.2.toString)).eraseDups
  let mut wrong := all.filterMap fun (n, _) =>
    if covered env all n then none else some s!"{n} cites no clause of docs/spec"
  for a in (cited.map (·.1)).eraseDups do
    match rules.lookup a, readAs.lookup a with
    | none, _ => wrong := s!"docs/spec has no clause {a}, cited by {by_ a}" :: wrong
    | some now, none => wrong := s!"  (\"{a}\", \"{now}\")," :: wrong
    | some now, some read =>
      if now != read then
        wrong := (s!"§{a} reads differently now. Read these against it, then write {now} for {read} " ++
          s!"in readAs: {by_ a}") :: wrong
  for (a, _) in readAs do
    if (by_ a).isEmpty then wrong := s!"readAs has {a}, which nothing cites" :: wrong
  unless wrong.isEmpty do logError ("\n".intercalate wrong.reverse)
  let leaves := rules.filter fun (a, _) => !rules.any fun (b, _) => a != b && covers a b
  let wanted := leaves.filter fun (a, _) => scope.any (covers · a) && !outside.any (covers ·.1 a)
  let behind := wanted.filter fun (a, _) => !cited.any (·.1 == a)
  let list := ", ".intercalate (behind.map (·.1))
  logInfo s!"{wanted.length} clauses of the slice, {behind.length} cited nowhere: {list}"

run_cmd check

end Meaning.Clauses
