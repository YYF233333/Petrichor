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
import Meaning.Course
import Meaning.Verify

namespace Meaning.Clauses
open Lean Elab Command

def readAs : List (String × String) := [
  ("1.2.3a", "75b27d8f5e75"), ("1.3.1a", "c7451a210229"), ("1.3.2a", "ec0e030075f3"),
  ("1.3.2b", "9546ea3a3027"), ("1.3.2c", "794aa430c5e8"), ("1.3.2d", "52aec6b744db"),
  ("1.3.2e", "cf9c20779054"), ("1.4.1", "fe20e238fb3a"), ("1.4.1.2a", "0c95d6f4591c"),
  ("1.4.1.2f", "a963788b9a9c"), ("1.4.1.3", "592ee9f59077"), ("1.4.1.3a", "5f94258d7402"),
  ("1.4.1.4", "a13b2057d6b8"), ("1.4.1.4c", "c4aabeb7e9e8"), ("1.4.2", "7b6eb022b260"),
  ("1.4.2a", "b44992fd7d05"), ("1.4.2b", "c92c06133ba0"), ("1.4.2e", "59a4024e4f7f"),
  ("1.5", "3a75b61a23cf"), ("1.5a", "c4964d3844ac"), ("2.1.1.1", "efbf75e002fa"),
  ("2.1.1.2", "c2366bc30800"), ("2.1.1.2a", "82de6e9862b5"), ("2.1.1.2b", "ff5ca1d39b81"),
  ("2.1.1.2c", "221865614d6c"), ("2.1.1.2d", "00830a72f3b8"), ("2.1.1.3", "bc05bd800da5"),
  ("2.1.1.4", "cc7acc77e709"), ("2.1.2.1", "bdca84179c8b"), ("2.1.2.2", "8f7f4063a928"),
  ("2.1.2.4", "2b2b7fa05f91"), ("2.2.1", "3a6f27758956"), ("2.2.2", "594faf78d22f"),
  ("2.2.2a", "89f21d4b9acd"), ("2.2.2b", "5b51f6ae0bd9"), ("2.2.3", "6e2b54034e4f"),
  ("2.2.3a", "d9503239dce3"), ("2.2.3a1", "dfe5736eb605"), ("2.2.3a2", "5cb0424359dc"),
  ("2.2.3a4", "f9233ee35460"), ("2.2.3a6", "b3853e58ccbf"), ("2.2.3a7", "23dc39a2c1fb"),
  ("2.2.3b", "258a0cafec76"), ("2.2.3c", "c1e19e6c223b"), ("2.3.1", "d6164a758444"),
  ("2.3.2", "50594ea071aa"), ("2.3.3a", "10cf4546471f"), ("2.3.3b", "5475bf1636b0"),
  ("2.3.3c", "6942daabfbf5"), ("2.3.4", "582b4fc11e6d"), ("2.3.5a2", "927c3ed9cb1a"),
  ("2.3.5b", "4e45d4a50ac6"), ("2.3.5d", "bf8af77df088"), ("2.4.1a", "64379844c130"),
  ("2.4.1b", "3348d9d86446"), ("2.4.1c", "9b29aaa3952e"), ("2.4.2", "a6e8f923e3d5"),
  ("2.4.3", "b92741061ff5"), ("2.4.4", "63aa27a8c211"), ("2.5", "da53dc0778d1"),
  ("2.5g", "9a7d60cc7438"), ("2.5h", "f9948c71cae4"), ("2.5i", "af584f707eb6"),
  ("2.6.1a", "bba3ea551175"), ("2.6.1b", "c7a86da6813e"), ("2.6.1c", "0fa00dddc060"),
  ("2.6.1d", "939f7500df9f"), ("2.6.1e", "64ce0917e210"), ("2.6.1f1", "85b397aedf5d"),
  ("2.6.1g", "a28996159744"), ("2.6.1g1", "15edc07658de"), ("2.6.1g2", "439c89b5dae2"),
  ("2.6.1g3", "80290a52edd2"), ("2.6.2", "ab6c08c458e7"), ("2.6.2.2a", "ae42f2658c87"),
  ("2.6.2.3a", "15a0eb89a175"), ("2.6.2.3b", "788b90cd6674"), ("2.6.2.3d", "5924462815f0"),
  ("2.6.3.1b", "53434f3b17bb"), ("2.6.3.1c", "f5c7ba49f3c3"), ("2.6.3.2", "c3cdf906a2f0"),
  ("2.6.3.2a", "2c098bfb2d11"), ("2.6.3.3a", "35fb946be218"), ("2.6.3.3b", "5ed4d0422a2a"),
  ("2.6.3.3c", "cc1f631609f6"), ("2.7.2.1a", "9f388a5eabdb"), ("3.1.1", "a75873a30134"),
  ("3.1.1.1", "de4624bf6036"), ("3.1.1.2a", "96a0fc8da2ee"), ("3.1.1.2c", "283f4b8fc18c"),
  ("3.1.1.3a", "0ef0853f5881"), ("3.1.1.3b", "cec6c7735686"), ("3.1.1.5", "378599fe0d55"),
  ("3.1.2d", "5d4a26695b45"), ("3.2.1", "885e8b46764a"), ("3.2.1a", "22c05eff42ce"),
  ("3.2.1b", "13a3848e214e"), ("3.2.1c", "7b1ad259c17e"), ("3.2.1d", "6dc5106560b1"),
  ("3.2.1e", "7d7752cee31d"), ("3.2.1g1", "e4e34ef8cd49"), ("3.2.1h", "30ebca3d81ce"),
  ("3.2.1h1", "855044d0d014"), ("3.2.1i", "5417ed71881a"), ("3.2.2a", "a01a21a58af7"),
  ("3.2.2b", "9bd90db3d5e7"), ("3.2.2c", "53bb6baf9e9d"), ("3.2.2d", "bfc9a0d2f8ac"),
  ("3.2.2f", "cc96815f4ffa"), ("3.2.2g", "60794044c063"), ("3.2.3", "e2718d6c25a6"),
  ("3.2.3.1", "cd13d8eca753"), ("3.2.3.2", "e494669c0ad8"), ("3.2.3.3a", "20ef42ab5c5a"),
  ("3.2.3.3b", "e4e92e118a63"), ("3.2.3.3c", "8b513140dd15"), ("3.2.3.6", "d67ebc3a9200"),
  ("3.2.4", "aaca1c0a1e0d"), ("3.2.4a", "73096cdee279"), ("3.2.4b", "cffd0be87cbd"),
  ("3.2.4g", "378f46840a89"), ("3.2.4h", "f459a6ced6cc"), ("3.3.1a", "1a49aa414bba"),
  ("3.3.2b", "b1a1834994b0"), ("3.5.1", "10e9f8e15cf3"), ("3.5.1a", "0076f2f021f0"),
  ("3.5.1c", "806f76875ac9"), ("3.5.1d", "b5e8a3e74d4f"), ("3.5.1e1", "2f6942deb974"),
  ("3.5.1e2", "b0c26cf1ce3f"), ("3.5.1e3", "439f725bac09"), ("3.5.1e5", "fc7354a55e6d"),
  ("3.5.2.2", "25ac7ab8d40a"), ("3.5.2.2a", "33eaa1f1d93b"), ("3.5.2.2b", "45ea69380540"),
  ("3.5.2.2c", "8058147b62d8"), ("3.5.2.2d", "7324f56760d9"), ("3.5.3", "91b57457cd8e"),
  ("3.5.3b", "d891c278b57d"), ("3.5.3c", "70c3e48aee67"), ("3.5.5.1", "5440d61d0ced"),
  ("3.5.5.2", "e1098d25d37a"), ("3.5.5.3", "ceb1fe2d60f9"), ("3.6.1", "1e43be4c71f0"),
  ("3.6.1a", "b463cef22a61"), ("3.6.1b", "9253004d0928"), ("3.6.1c", "22fb1af2ab49"),
  ("3.6.1e", "925f69c3d16f"), ("3.6.2", "d13ba9f3ba8d"), ("3.6.3.1", "8ea5de0f2b85"),
  ("3.6.3.2", "be1639cc7cab"), ("3.6.3.3", "35c7868aef0b"), ("3.6.3.3a", "43424d04d5f2"),
  ("3.6.3.3b", "25c1e8b4858d"), ("3.7.1.1", "10d8afd5b979"), ("3.7.1.5b", "c555dbb33bb7"),
  ("4.1.1.1", "900eb390b2fe"), ("4.1.1.1a", "362b0a1b3b61"), ("4.1.1.1b", "cd3497be0f26"),
  ("4.1.1.1c", "3eada789ac1d"), ("4.1.1.1d", "5ee32bd15547"), ("4.1.1.2a", "1b4b00db04b9"),
  ("4.1.2.1", "5ad5ba72ccf3"), ("4.1.2.2", "6d77ac8ecae0"), ("4.1.2.3", "1396e4bf7caf"),
  ("4.1.3.1", "0e41963ed7a9"), ("4.1.3.1a", "b04536a52c20"), ("4.1.3.1b", "692b8a5e7c32"),
  ("4.1.3.1c", "9f171fbba497"), ("4.1.3.1d", "9a8b3247184b"), ("4.1.3.2a", "27dbfc7dcf0d"),
  ("4.1.3.2b", "8c06ccf8d6fe"), ("4.1.3.2b1", "fa796d899dbe"), ("4.1.3.2b2", "05ce8415842c"),
  ("4.1.3.2b3", "ac60558199b7"), ("4.2.1a", "be3897fb8aa4"), ("4.2.1b", "5b66bad14746"),
  ("4.2.1c", "1d22fc10d5a8"), ("4.2.1d", "15558da42992"), ("4.2.2.1", "4ea5667d68bd"),
  ("4.2.2.2", "60ca16357db0"), ("4.2.2.2b", "a5bb77cddddf"), ("4.3.1.1a", "139023182154"), ("4.3.1.1b", "b46131b8fc7e"), ("4.3.1.1c", "91839c394246"),
  ("4.3.1.2a", "8ec340d7cf6a"), ("4.3.1.2b", "2ede018ca491"), ("4.3.1.2d", "621260989c0e"), ("4.3.1.2e", "38f821b015d6"),
  ("4.3.1.3", "8c6e0872ee34"), ("4.3.1.4", "3f13445eebea"), ("4.3.2.1", "70561adbfe41"),
  ("4.3.2.2", "7a8c9d71a8e5"), ("4.3.2.2a", "11a4dd3a4f89"), ("4.3.2.2b", "8ae015f12110"),
  ("4.3.2.2c", "dcc6b646caec"), ("4.3.2.2d", "25667c865e52"), ("4.3.2.3a", "4b34caf0f6dd"),
  ("4.3.2.3b", "924acffbde2d"), ("4.3.2.3c", "8ab65a35f7ce"), ("4.4.1a", "35984d50de1b"),
  ("4.4.1b", "5df4bcde7d57"), ("4.4.1d", "afec5f12aba2"), ("4.4.1e", "6dbd3645456b"),
  ("4.4.2", "0f08f09def0a"), ("4.4.2a", "ab1bbbe20c1a"), ("4.4.2b", "51f795759ab5"),
  ("4.4.2c", "9e4140bdff97"), ("4.4.2d", "effee499035c"), ("4.4.2e", "4219dfa46993"),
  ("4.4.2f", "42f48543e5fa"), ("4.4.2h", "450b41b93322"), ("4.4.3", "372f56a9376c"),
  ("4.4.3.1", "a77769aede3b"), ("4.4.3.2", "25522bd74fae"), ("4.4.4.1a", "6879d2120fd4"),
  ("4.4.4.1b", "24d0be3dd384"), ("4.4.4.2a", "35784035dfc9"), ("4.4.4.2b", "fa8b2157c9b7"),
  ("4.4.4.2c", "28a55dad9c55"), ("4.5.1a", "5a94be493047"), ("4.5.1b", "b0d65b21ee77"),
  ("4.5.1c", "1320bc78116f"), ("4.5.1d", "50c2808ee38d"), ("4.5.1e", "4bc3b6676500"),
  ("4.5.1e1", "1a04ab308f49"), ("4.5.1e2", "e6b53ffceb8d"), ("4.5.1e3", "9fa6aa442c3e"),
  ("4.5.1f2", "35ae1e2913a2"), ("4.5.1f3", "7ffb0a3bb8dc"), ("5.1.1", "047825fabf1d"),
  ("5.1.1.1", "9c210a3c7371"), ("5.1.1.2", "ead21c861b54"), ("5.1.1.3", "fc7e510277ee"),
  ("5.1.2.1", "4f39d31eae72"), ("5.1.2.2", "4c09f15edada"), ("5.1.2.2a", "dd5d9d71e9ee"),
  ("5.1.2.2b1", "3cc59d16a617"), ("5.1.2.2b2", "01bef2649e67"), ("5.1.2.2c", "e0502691e79a"),
  ("5.1.2.2d1", "f47d100c245d"), ("5.1.2.2d2", "644926c991aa"), ("5.1.2.2d2a", "4513b83f4d44"),
  ("5.1.2.2d3", "88d6e10fd646"), ("5.2", "f7cfc41d655e"), ("5.2.1a", "35246d15db95"),
  ("5.2.1a1", "ba54b9fce657"), ("5.2.1a2", "c06f5176f08d"), ("5.2.1a3", "c0e0f6a8ed33"),
  ("5.2.1b", "e81874be8d21"), ("5.2.2", "c904e35b7480"), ("5.2.2.1", "f9cf97574264"),
  ("5.2.2.1a", "5f34f8ff1d87"), ("5.2.2.1b", "1a303b1c837b"), ("5.2.2.1d1", "9e711a3ac10b"),
  ("5.2.2.2", "a83d934b9f07"), ("6.1.1", "dca811c72a9d"), ("6.1.1a", "85bbdc58c239"),
  ("6.1.1c", "3e2fa6ba9fdc"), ("6.1.1d", "07f82eaeab73"), ("6.1.1e", "ff6c35115da2"),
  ("6.1.2.1a1", "c5e6116c35e5"), ("6.1.2.2", "37270c5514ae"),
  ("6.1.2.2c", "f66cddab5e3d"), ("6.1.2.2d", "041718255847"), ("6.1.2.2e", "cb9b9f442830"),
  ("6.1.2.2f", "3279e22ebd31"), ("6.1.2.3", "ae5cacb61a7e"), ("6.1.2.3a", "4b25a4c5b92a"),
  ("6.1.2.3b", "0f9b631b9910"), ("6.1.2.3c", "229055eb4bd2"),
  ("6.2.1", "a3fd57ce40b3"), ("6.2.1a", "f96072f78279"), ("6.2.1b", "f891c1cf9def"),
  ("6.2.2d", "84c2462d6515"), ("6.3.1", "c5a277609cdf"), ("6.3.1.1", "acaa447a6e92"),
  ("6.3.1a", "72e724faeae6"), ("6.3.2.1", "96a8f337b1cd"), ("6.3.2.1c", "25874653a3c7"),
  ("6.4.2", "e9cb0a9bfe0f"), ("6.4.2a", "b04161be5898"), ("6.4.2b", "c608139d4816"),
  ("6.4.2c", "799419bccd0e"), ("6.4.2d", "419615eb37e7"), ("6.4.2e", "9528c2ed2b03")]

/-- Sections that say something beside their points. Every other heading with points only introduces them (index.py). -/
def own : List String :=
  ["1.3", "1.3.3", "1.4", "1.4.1", "1.4.2", "1.5", "1.5z", "1.6", "2.1.4", "2.5", "2.6.2", "2.7", "3.1.1", "3.1.3",
   "3.2.1", "3.2.3", "3.2.4", "3.4.4", "3.5.1", "3.5.3", "3.5.4", "3.6.1", "3.7.1", "3.7.2", "4.4.2", "4.4.3",
   "4.5.2", "5.1.1", "5.2", "5.2.2", "5.3.1", "5.3.2", "5.3.5", "6.1.1", "6.3.1", "6.4.1", "6.4.2", "6.5.2",
   "6.6.1", "7.2", "7.3", "7.3.2"]

/-- What a section says beside its points, where that alone is meant and not what is below it. Read in full. -/
def headings : List (String × String) := [
  ("1.3", "the parser reads it, and the statement begins at its tree"),
  ("1.4", "the parser reads it, and the statement begins at its tree"), ("2.7", "type parameters"),
  ("3.7.1", "narrowing, which comes from `None`, `is` and `match`")]

/-- What the slice does not have, by address with all below it. Each of these clauses was read in full, and none
speaks of a form in the slice. -/
def outside : List (String × String) := [
  ("1.1", "the parser reads it, and the statement begins at its tree"),
  ("1.2.1", "the parser reads it, and the statement begins at its tree"),
  ("1.2.2", "the parser reads it, and the statement begins at its tree"),
  ("1.2.3b", "the parser reads it, and the statement begins at its tree"),
  ("1.2.3c", "the parser reads it, and the statement begins at its tree"), ("1.2.4", "lambdas"),
  ("1.3.1b", "the grammar of chapter 1 refuses these names and heads; 27 programs tried"),
  ("1.3.1c", "the grammar of chapter 1 refuses these names and heads; 27 programs tried"),
  ("1.3.1d", "the parser reads it, and the statement begins at its tree"),
  ("1.3.2f", "the parser reads it, and the statement begins at its tree"),
  ("1.3.2g", "the parser reads it, and the statement begins at its tree"),
  ("1.3.2h", "the parser reads it, and the statement begins at its tree"),
  ("1.3.3", "the parser reads it, and the statement begins at its tree"),
  ("1.4.1.1", "the grammar of chapter 1 refuses these names and heads; 27 programs tried"), ("1.4.1.2b", "enums"),
  ("1.4.1.2c", "methods of structs, which have no node; the parser keeps other members out"), ("1.4.1.2d", "interfaces"),
  ("1.4.1.2e", "accessors"), ("1.4.1.3b", "parameters that can be left out"), ("1.4.1.3c", "parameters that can be left out"),
  ("1.4.1.4a", "function types"), ("1.4.1.4b", "the parser reads it, and the statement begins at its tree"),
  ("1.4.1.5", "type parameters"), ("1.4.2c", "node paths"),
  ("1.4.2d", "the parser reads it, and the statement begins at its tree"), ("1.4.2f", "type arguments in expressions"),
  ("1.5b", "`await` and `e?`"), ("1.5c", "`is`"), ("1.5d", "precedence: the source's tree is the parser's"),
  ("1.5e", "precedence: the source's tree is the parser's"), ("1.5f", "precedence: the source's tree is the parser's"),
  ("1.5g", "precedence: the source's tree is the parser's"), ("1.5h", "precedence: the source's tree is the parser's"),
  ("1.5i", "precedence: the source's tree is the parser's"), ("1.5j", "precedence: the source's tree is the parser's"),
  ("1.5k", "precedence: the source's tree is the parser's"), ("1.5l", "precedence: the source's tree is the parser's"),
  ("1.5m", "precedence: the source's tree is the parser's"), ("1.5n", "precedence: the source's tree is the parser's"),
  ("1.5o", "precedence: the source's tree is the parser's"), ("1.5p", "precedence: the source's tree is the parser's"),
  ("1.5q", "precedence: the source's tree is the parser's"), ("1.5r", "precedence: the source's tree is the parser's"),
  ("1.5s", "precedence: the source's tree is the parser's"), ("1.5t", "precedence: the source's tree is the parser's"),
  ("1.5u", "precedence: the source's tree is the parser's"), ("1.5v", "precedence: the source's tree is the parser's"),
  ("1.5w", "precedence: the source's tree is the parser's"), ("1.5x", "precedence: the source's tree is the parser's"),
  ("1.5y", "precedence: the source's tree is the parser's"), ("1.5z", "precedence: the source's tree is the parser's"),
  ("1.6", "patterns"), ("2.1.1.2e", "autoloads; the names of other files are in 2.1.1.2"), ("2.1.1.5", "abstract classes"),
  ("2.1.1.6", "type parameters"), ("2.1.2.3", "methods of structs"), ("2.1.3", "interfaces"), ("2.1.4", "enums"),
  ("2.2.3a3", "vectors and other values of the engine"), ("2.2.3a5", "enums"), ("2.2.4", "accessors"),
  ("2.3.5a1", "`is` and `as`"), ("2.3.5a3", "classes as values"), ("2.3.5c", "autoloads"), ("2.3.6", "type parameters"),
  ("2.3.7", "aliases"), ("2.4.5", "access by name"), ("2.5a", "`@tool`"), ("2.5b", "`@icon`"), ("2.5c", "`@static_unload`"),
  ("2.5d", "`@parent` and `@owner`"), ("2.5e", "`@abstract`"), ("2.5f", "`@readonly`"), ("2.5j", "`@export`"),
  ("2.5k", "`@rpc`"), ("2.5l", "`@warning_ignore`"), ("2.6.1f2", "Result"), ("2.6.1f3", "Settled"),
  ("2.6.1f4", "errors and reasons as values"), ("2.6.1h", "functions, signals and tasks as values"),
  ("2.6.2.1", "functions and signals as values"), ("2.6.2.2b", "interfaces"), ("2.6.2.2c", "scenes"),
  ("2.6.2.2d", "type parameters"), ("2.6.2.3c", "functions as values"), ("2.6.3.1a", "async functions"),
  ("2.6.3.1d", "type parameters"), ("2.6.3.2b", "interfaces"), ("2.6.3.2c", "functions that the engine calls"),
  ("2.6.3.4", "interfaces"), ("3.1.1.2b", "enums"), ("3.1.1.3c", "type parameters"), ("3.1.1.3d", "type parameters"),
  ("3.1.1.4", "Result"), ("3.1.2a", "`T(e)`"), ("3.1.2b", "`T(e)`"), ("3.1.2c", "`T(e)`"), ("3.1.2e", "encoding as data"),
  ("3.1.2f", "`Array(e)`"), ("3.1.2g", "`T.try_from`"), ("3.1.3", "`is` and `as`"), ("3.2.1f", "`a if c else b`"),
  ("3.2.1g2", "`Some(e)`"), ("3.2.1g3", "Result"), ("3.2.1h2", "lambdas"), ("3.2.2e", "lambdas"),
  ("3.2.3.4", "literals with objects of several classes"), ("3.2.3.5", "tasks and functions"), ("3.2.4c", "`for`"),
  ("3.2.4d", "formats"), ("3.2.4e", "function values"), ("3.2.4f", "tasks"), ("3.2.4i", "`for`"), ("3.2.4j", "`for`"),
  ("3.3.1b", "function values"), ("3.3.1c", "function values"), ("3.3.1d", "function values"),
  ("3.3.2a", "functions of the engine with several signatures"), ("3.3.2c", "functions of the engine with several signatures"),
  ("3.3.3", "function values"), ("3.3.4", "function values"), ("3.3.5", "lambdas"), ("3.5.1b", "vectors"), ("3.5.1e4", "`in`"),
  ("3.5.2.1", "methods of `T?` and Result"), ("3.5.3a", "constants of the engine"), ("3.5.4", "type parameters"),
  ("3.6.1.1", "encoding as data"), ("3.6.1.2", "type parameters"), ("3.6.1.3", "type parameters"),
  ("3.6.1d", "encoding as data"), ("3.7.1.2", "narrowing, which comes from `None`, `is` and `match`"),
  ("3.7.1.3", "function values"), ("3.7.1.4", "narrowing, which comes from `None`, `is` and `match`"),
  ("3.7.1.5a", "branches; a body of the slice is one block"), ("3.7.1.5c", "branches; a body of the slice is one block"),
  ("3.7.1.5d", "branches; a body of the slice is one block"), ("4.1.1.1b1", "parameters that can be left out"),
  ("4.1.1.1b2", "methods of `T?`"), ("4.1.1.2b", "`e?`"), ("4.1.1.3", "`assert`"), ("4.1.2.3", "batches that yield"),
  ("4.1.2.4a", "destructors"), ("4.2.2.1a", "`free`"), ("4.2.2.2a", "scripts put on an object"), ("4.2.2.2c", "notifications"),
  ("4.2.3", "function values"), ("4.3.1.1d", "`match` and `for`"),
  ("4.3.1.2c", "`for`"), ("4.4.1c", "vectors"), ("4.4.2g", "tasks, signals, functions"),
  ("4.4.3.3", "hashes, which no program of the slice sees"), ("4.5.1f1", "callbacks"), ("4.5.2", "`for`"),
  ("4.5.3", "`match`"), ("5.1.2.2b3", "scenes"), ("5.1.2.2d2b", "scenes"), ("5.1.2.2d4", "scenes"), ("5.2.2.1c", "tasks"),
  ("5.2.2.1d2", "tasks"), ("5.2.2.3", "threads"), ("6.1.1b", "enums"), ("6.1.1f", "functions as values"),
  ("6.1.1g", "signals"), ("6.1.2.1a2", "values that the host hands in"),
  ("6.1.2.1a3", "`is` and `as`; `==` converts nothing in 4.4.2"), ("6.1.2.1b", "values that the host hands in"),
  ("6.1.2.1c", "values that the host hands in"), ("6.1.2.1d", "values that the host hands in"),
  ("6.1.2.2a", "values that the host hands in"), ("6.1.2.2b", "values that the host hands in"),
  ("6.1.2.2g", "objects that were freed"), ("6.2.1c", "async functions and functions that the engine calls"),
  ("6.2.2a", "objects from the engine; no property of the slice gives one"), ("6.2.2b", "functions of the engine"),
  ("6.2.2c", "functions of the engine"), ("6.2.3", "`free` and `try_`"), ("6.3.1.2", "`@export`"), ("6.3.1.3", "`@rpc`"),
  ("6.3.1.4", "functions that the engine calls"), ("6.3.1b", "scripts put on an object"), ("6.3.1c", "the editor"),
  ("6.3.1d", "access by name"), ("6.3.2.1a", "access by name; a step of a case enters its function directly"),
  ("6.3.2.1b", "access by name"), ("6.3.2.1d", "access by name"), ("6.3.2.1e", "access by name"),
  ("6.3.2.1f", "access by name"), ("6.3.2.1g", "access by name"), ("6.3.2.2", "what the engine is told of a method"),
  ("6.3.2.3", "lists of properties by code"), ("6.3.3", "functions as values"), ("6.3.4", "signals"),
  ("6.4.1", "`Variant(e)` and `T.try_from`")]

/-- The same by the subject of the section and the first words of each clause alone. -/
def unread : List (String × String) := [
  ("2.7.1", "type parameters"), ("2.7.2.1b", "type parameters"), ("2.7.2.1c", "type parameters"),
  ("2.7.2.2", "type parameters"), ("2.7.2.3", "type parameters"), ("2.7.2.4", "type parameters"),
  ("2.7.2.5", "type parameters"), ("2.7.2.6", "type parameters"), ("2.7.2.7", "type parameters"), ("2.7.3", "type parameters"),
  ("3.4", "signals and tasks"), ("3.7.2", "`match`"), ("3.7.3", "`for`"), ("3.8", "`match`"), ("5.3", "tasks"),
  ("6.5", "`@export`"), ("6.6", "scenes and the project"), ("7", "tools and migration")]

/-- Clauses that speak of a form in the slice and that nothing states. Printed with every build. -/
def behind : List (String × String) := [

  ("6.1.2.3d", "a key `None` that the outside has written as an object without a number: `World` has no such object")]

/-- Clauses that something cites, and what of them is not stated. -/
def missing : List (String × String) := [
  ("2.1.1.2a", "the names of the engine are those of the pinned API"), ("2.6.1d", "interfaces, scenes and weak references"),
  ("2.6.1e", "enums"), ("2.6.2.2a", "interfaces"), ("2.6.2.3b", "Result, Task and Settled"),
  ("2.6.2.3d", "parameterized types of the program"), ("2.6.3.1b", "parameters that can be left out"),
  ("3.1.2d", "`Array(p)`, and a packed array of anything but a literal"),
  ("3.2.2b", "interfaces, and parameters that can be left out"), ("3.2.4", "`for`, formats, calls and tasks"),
  ("3.5.1", "enums"), ("3.5.3", "all but `print`, `str` and `len`"), ("3.6.1", "enums and type parameters"),
  ("3.6.1c", "enums and Result"), ("3.6.1e", "what the engine then finds in such a dictionary"),
  ("4.3.1.1c", "`if`, `match`, `when` and `for`"), ("4.3.1.2e", "the children of a task that ends"),
  ("6.1.1", "what the values do on their way"), ("6.1.1a", "what the values do on their way"),
  ("6.1.1c", "what the values do on their way"), ("6.1.1d", "what the values do on their way"),
  ("6.1.1e", "what the values do on their way"), ("6.1.2.2c", "interfaces"), ("6.1.2.2e", "containers that come in, or go into a container behind a bare one"),
  ("6.1.2.2f", "objects of another class, enums and functions"), ("6.1.2.3b", "keys that were freed, functions and signals"),
  ("6.2.2d", "all but the one narrow property of the slice"),
  ("6.3.1", "an override that opens another signature"), ("6.3.1.1", "signals and type parameters")]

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
  `Meaning.Hand, `Meaning.World, `Meaning.Value, `Meaning.Act, `Meaning.Method, `Meaning.Run, `Meaning.Steps, `Meaning.Course, `Meaning.Verify]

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

/-- Fails the build where the tie is broken: a definition without a clause, a clause that reads differently now, or one of chapters 1 to 7
that no definition cites and no list has. That one is cited does not say that all of it is stated: `missing` has what
is known to be left, and what else is not stated ends in `Out.later`. -/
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
  -- A clause is a point without points of its own, or a section that says something beside them.
  let clauses := (rules.map (·.1)).filter fun a => own.contains a || !rules.any fun (b, _) => a != b && covers a b
  let lists := [outside, unread, behind]
  let listed (a : String) := (headings.any (·.1 == a)) || lists.any (·.any (covers ·.1 a))
  let states (a : String) := cited.any (·.1 == a)
  for a in clauses do
    if !states a && !listed a then wrong := s!"§{a} is cited by no definition and stands in no list" :: wrong
    if states a && listed a then wrong := s!"§{a} stands in a list, and is cited by {by_ a}" :: wrong
  for (a, _) in headings ++ lists.flatten do
    unless clauses.any (covers a) do wrong := s!"a list has {a}, which is no clause of docs/spec" :: wrong
  for (a, _) in missing do
    unless states a do wrong := s!"`missing` has {a}, which nothing cites" :: wrong
  unless wrong.isEmpty do logError ("\n".intercalate wrong.reverse)
  let under (l : List (String × String)) := (clauses.filter fun a => !states a && l.any (covers ·.1 a)).length
  let open_ := ", ".intercalate (behind.map (·.1))
  logInfo s!"{clauses.length} clauses: {(clauses.filter states).length} cited, {missing.length} of these in part; {under outside + headings.length} outside by reading, {under unread} by first words; {under behind} not stated: {open_}"

run_cmd check

end Meaning.Clauses
