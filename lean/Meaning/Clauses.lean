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
  ("1.2.3a", "75b27d8f5e75"), ("1.3.1a", "ea66abc786d0"), ("1.3.2a", "ec0e030075f3"),
  ("1.3.2b", "9546ea3a3027"), ("1.3.2c", "a9270aa04ed6"), ("1.3.2d", "971135fcfd7a"),
  ("1.3.2e", "bd9d9f1f42aa"), ("1.4.1", "c09b2ab6bd52"), ("1.4.1.2a", "0c95d6f4591c"),
  ("1.4.1.2f", "006e43804b09"), ("1.4.1.3", "592ee9f59077"), ("1.4.1.3a", "d280df2a06a8"),
  ("1.4.1.4", "a13b2057d6b8"), ("1.4.1.4c", "c4aabeb7e9e8"), ("1.4.2", "b3e13d80e21f"),
  ("1.4.2a", "b44992fd7d05"), ("1.4.2b", "d4a81cff3eca"), ("1.4.2e", "59a4024e4f7f"),
  ("1.5", "3a75b61a23cf"), ("1.5a", "c4964d3844ac"), ("2.1.1.1", "efbf75e002fa"),
  ("2.1.1.2", "c2366bc30800"), ("2.1.1.2a", "82de6e9862b5"), ("2.1.1.2b", "ff5ca1d39b81"),
  ("2.1.1.2c", "221865614d6c"), ("2.1.1.2d", "00830a72f3b8"), ("2.1.1.3", "b013f36180f1"),
  ("2.1.1.4", "cc7acc77e709"), ("2.1.2.1", "bdca84179c8b"), ("2.1.2.2", "8f7f4063a928"),
  ("2.1.2.4", "2b2b7fa05f91"), ("2.2.1", "3a6f27758956"), ("2.2.2", "594faf78d22f"),
  ("2.2.2a", "73867a205e85"), ("2.2.2a1", "022979227766"), ("2.2.2a2", "95cfd4baf8da"), ("2.2.2a3", "b51b06f59a0f"), ("2.2.2a4", "e589e7c3ae17"), ("2.2.2b", "9f30636341c7"), ("2.2.3", "6e2b54034e4f"),
  ("2.2.3a", "d9503239dce3"), ("2.2.3a1", "dfe5736eb605"), ("2.2.3a2", "5cb0424359dc"),
  ("2.2.3a4", "f9233ee35460"), ("2.2.3a6", "b3853e58ccbf"), ("2.2.3a7", "23dc39a2c1fb"),
  ("2.2.3b", "258a0cafec76"), ("2.2.3c", "c1e19e6c223b"), ("2.3.1", "d6164a758444"),
  ("2.3.2", "d6d1d2067392"), ("2.3.3a", "10cf4546471f"), ("2.3.3b", "5475bf1636b0"),
  ("2.3.3c", "6942daabfbf5"), ("2.3.4", "582b4fc11e6d"), ("2.3.5a", "54e641b2f77b"), ("2.3.5a2", "927c3ed9cb1a"),
  ("2.3.5b", "4e45d4a50ac6"), ("2.3.5d", "96d3d7c719c8"), ("2.4.1a", "64379844c130"),
  ("2.4.1b", "3348d9d86446"), ("2.4.1c", "9b29aaa3952e"), ("2.4.2", "a6e8f923e3d5"),
  ("2.4.3", "b92741061ff5"), ("2.4.4", "63aa27a8c211"), ("2.5", "da53dc0778d1"),
  ("2.5g", "9a7d60cc7438"), ("2.5h", "f9948c71cae4"), ("2.5i", "af584f707eb6"),
  ("2.6.1a", "bba3ea551175"), ("2.6.1b", "c7a86da6813e"), ("2.6.1c", "0fa00dddc060"),
  ("2.6.1d", "939f7500df9f"), ("2.6.1e", "64ce0917e210"), ("2.6.1f1", "85b397aedf5d"),
  ("2.6.1g", "a28996159744"), ("2.6.1g1", "15edc07658de"), ("2.6.1g2", "439c89b5dae2"),
  ("2.6.1g3", "80290a52edd2"), ("2.6.2", "ab6c08c458e7"), ("2.6.2.2", "755bef9c9be1"), ("2.6.2.2a", "ae42f2658c87"),
  ("2.6.2.3", "488501e597cd"),
  ("2.6.2.3a", "15a0eb89a175"), ("2.6.2.3b", "788b90cd6674"), ("2.6.2.3d", "5924462815f0"), ("2.6.3.1", "49e4c797f119"),
  ("2.6.3.1b", "53434f3b17bb"), ("2.6.3.1c", "467c754d037e"), ("2.6.3.2", "c3cdf906a2f0"),
  ("2.6.3.2a", "3b5be8ee0e14"), ("2.6.3.2d", "1e370a604905"), ("2.6.3.2e", "47f77ab143a0"),
  ("2.6.3.3a", "f5d8b0ad8e1f"), ("2.6.3.3b", "8604ff5d70f5"),
  ("2.6.3.3c", "cc1f631609f6"), ("2.7.2.1a", "9f388a5eabdb"), ("3.1.1", "5ab5d5cd0295"),
  ("3.1.1.1", "de4624bf6036"), ("3.1.1.2a", "96a0fc8da2ee"), ("3.1.1.2c", "a0fa8a46001b"), ("3.1.1.2e", "0b0906d1cd06"),
  ("3.1.1.3", "4aebe2bd4954"), ("3.1.1.3a", "72d4fa033139"), ("3.1.1.3b", "a70a3c54917b"), ("3.1.1.5", "378599fe0d55"),
  ("3.1.2d", "5d4a26695b45"), ("3.2.1", "46a061ccf88c"), ("3.2.1a", "22c05eff42ce"),
  ("3.2.1b", "13a3848e214e"), ("3.2.1c", "7b1ad259c17e"), ("3.2.1d", "6dc5106560b1"),
  ("3.2.1e", "7d7752cee31d"), ("3.2.1g1", "e4e34ef8cd49"), ("3.2.1h", "30ebca3d81ce"),
  ("3.2.1h1", "143a07e9e343"), ("3.2.1j", "5417ed71881a"), ("3.2.2a", "a01a21a58af7"),
  ("3.2.2b", "9bd90db3d5e7"), ("3.2.2c", "53bb6baf9e9d"), ("3.2.2d", "bfc9a0d2f8ac"),
  ("3.2.2f", "cc96815f4ffa"), ("3.2.2g", "60794044c063"), ("3.2.3", "69b3648baf2a"),
  ("3.2.3.1", "c937da7c1e61"), ("3.2.3.2", "1665ae08176d"), ("3.2.3.3", "704ca86fe0af"), ("3.2.3.3a", "20ef42ab5c5a"),
  ("3.2.3.3b", "e4e92e118a63"), ("3.2.3.3c", "8b513140dd15"), ("3.2.3.6", "83b18e2fda47"),
  ("3.2.4", "7e9eb2723416"), ("3.2.4a", "73096cdee279"), ("3.2.4b", "cffd0be87cbd"),
  ("3.2.4g", "378f46840a89"), ("3.2.4h", "f459a6ced6cc"), ("3.3.1a", "1a49aa414bba"),
  ("3.3.2b", "b1a1834994b0"), ("3.5.1", "10e9f8e15cf3"), ("3.5.1a", "8fc5f7cfaab8"),
  ("3.5.1c", "806f76875ac9"), ("3.5.1d", "b5e8a3e74d4f"), ("3.5.1e1", "11a4bece33ce"),
  ("3.5.1e2", "9c20030c7f39"), ("3.5.1e3", "439f725bac09"), ("3.5.1e5", "fc7354a55e6d"),
  ("3.5.2.2", "25ac7ab8d40a"), ("3.5.2.2a", "33eaa1f1d93b"), ("3.5.2.2b", "45ea69380540"),
  ("3.5.2.2c", "8058147b62d8"), ("3.5.2.2d", "7324f56760d9"), ("3.5.3", "91b57457cd8e"),
  ("3.5.3b", "d891c278b57d"), ("3.5.3c", "70c3e48aee67"), ("3.5.5.1", "5440d61d0ced"),
  ("3.5.5.2", "e1098d25d37a"), ("3.5.5.3", "ceb1fe2d60f9"), ("3.6.1", "1e43be4c71f0"),
  ("3.6.1a", "b463cef22a61"), ("3.6.1b", "9253004d0928"), ("3.6.1c", "22fb1af2ab49"),
  ("3.6.1e", "925f69c3d16f"), ("3.6.2", "d13ba9f3ba8d"), ("3.6.3.1", "8ea5de0f2b85"),
  ("3.6.3.2", "be1639cc7cab"), ("3.6.3.3", "35c7868aef0b"), ("3.6.3.3a", "43424d04d5f2"),
  ("3.6.3.3b", "25c1e8b4858d"), ("3.7.1.1", "10d8afd5b979"), ("3.7.1.5b", "c555dbb33bb7"),
  ("4.1.1.1", "900eb390b2fe"), ("4.1.1.1a", "362b0a1b3b61"), ("4.1.1.1b", "cd3497be0f26"),
  ("4.1.1.1b1", "dd82f02fe2dc"),
  ("4.1.1.1c", "3eada789ac1d"), ("4.1.1.1d", "5ee32bd15547"), ("4.1.1.2a", "1b4b00db04b9"),
  ("4.1.2.1", "5ad5ba72ccf3"), ("4.1.2.2", "6d77ac8ecae0"), ("4.1.2.3", "1396e4bf7caf"), ("4.1.2.3b", "6bd62077bb47"), ("4.1.2.4", "bca6cc6e3732"),
  ("4.1.2.4a", "556ff281ebe8"),
  ("4.1.3.1", "0e41963ed7a9"), ("4.1.3.1a", "30cf65c23dc6"), ("4.1.3.1b", "692b8a5e7c32"),
  ("4.1.3.1c", "9f171fbba497"), ("4.1.3.1d", "9a8b3247184b"), ("4.1.3.2a", "27dbfc7dcf0d"),
  ("4.1.3.2b", "8c06ccf8d6fe"), ("4.1.3.2b1", "fa796d899dbe"), ("4.1.3.2b2", "05ce8415842c"),
  ("4.1.3.2b3", "ac60558199b7"), ("4.2.1a", "be3897fb8aa4"), ("4.2.1b", "5b66bad14746"),
  ("4.2.1c", "1d22fc10d5a8"), ("4.2.1d", "15558da42992"), ("4.2.2.1", "4ea5667d68bd"),
  ("4.2.2.2", "60ca16357db0"),
  ("4.2.2.2a", "ec8d69d0ed29"), ("4.2.2.2c", "9d20a2b90a41"),
  ("4.2.2.2b", "a5bb77cddddf"), ("4.3.1.1a", "139023182154"), ("4.3.1.1b", "b46131b8fc7e"),
  ("4.3.1.1c", "91839c394246"),
  ("4.3.1.2a", "8ec340d7cf6a"), ("4.3.1.2b", "2ede018ca491"), ("4.3.1.2d", "621260989c0e"),
  ("4.3.1.2e", "38f821b015d6"),
  ("4.3.1.3", "8c6e0872ee34"), ("4.3.1.4", "407e45350241"), ("4.3.2.1", "70561adbfe41"),
  ("4.3.2.2", "7a8c9d71a8e5"), ("4.3.2.2a", "11a4dd3a4f89"), ("4.3.2.2b", "8ae015f12110"),
  ("4.3.2.2c", "dcc6b646caec"), ("4.3.2.2d", "25667c865e52"), ("4.3.2.3", "e3a8448180a8"), ("4.3.2.3a", "4b34caf0f6dd"),
  ("4.3.2.3b", "924acffbde2d"), ("4.3.2.3c", "8ab65a35f7ce"), ("4.4.1a", "35984d50de1b"),
  ("4.4.1b", "5df4bcde7d57"), ("4.4.1c", "eaaadec21bec"), ("4.4.1d", "afec5f12aba2"), ("4.4.1e", "6dbd3645456b"),
  ("4.4.2", "0f08f09def0a"), ("4.4.2a", "ab1bbbe20c1a"), ("4.4.2b", "18506c64748c"),
  ("4.4.2c", "9e4140bdff97"), ("4.4.2d", "effee499035c"), ("4.4.2e", "4219dfa46993"),
  ("4.4.2f", "670b75da64d3"), ("4.4.2h", "450b41b93322"), ("4.4.3", "372f56a9376c"),
  ("4.4.3.1", "a77769aede3b"), ("4.4.3.2", "25522bd74fae"), ("4.4.3.3", "aadb438b4a67"), ("4.4.4.1a", "6879d2120fd4"),
  ("4.4.4.1b", "24d0be3dd384"), ("4.4.4.2a", "35784035dfc9"), ("4.4.4.2b", "fa8b2157c9b7"),
  ("4.4.4.2c", "07e1eedff241"), ("4.5.1a", "5a94be493047"), ("4.5.1b", "b0d65b21ee77"),
  ("4.5.1c", "1320bc78116f"), ("4.5.1d", "8e1b9ca36fb6"), ("4.5.1e", "4bc3b6676500"),
  ("4.5.1e1", "1a04ab308f49"), ("4.5.1e2", "e6b53ffceb8d"), ("4.5.1e3", "9fa6aa442c3e"),
  ("4.5.1f2", "35ae1e2913a2"), ("4.5.1f3", "ba73fa6f3363"), ("5.1.1", "047825fabf1d"),
  ("5.1.1.1", "9c210a3c7371"), ("5.1.1.2", "ead21c861b54"), ("5.1.1.3", "fc7e510277ee"),
  ("5.1.2.1", "4f39d31eae72"), ("5.1.2.2", "4c09f15edada"), ("5.1.2.2a", "dd5d9d71e9ee"),
  ("5.1.2.2b1", "3cc59d16a617"), ("5.1.2.2b2", "01bef2649e67"), ("5.1.2.2c", "e0502691e79a"),
  ("5.1.2.2d1", "f47d100c245d"), ("5.1.2.2d2", "644926c991aa"), ("5.1.2.2d2a", "4513b83f4d44"),
  ("5.1.2.2d3", "88d6e10fd646"), ("5.2", "f7cfc41d655e"), ("5.2.1a", "35246d15db95"),
  ("5.2.1a1", "ba54b9fce657"), ("5.2.1a2", "c06f5176f08d"), ("5.2.1a3", "b2d08e785dd8"),
  ("5.2.1b", "e81874be8d21"), ("5.2.2", "c904e35b7480"), ("5.2.2.1", "f9cf97574264"),
  ("5.2.2.1a", "5f34f8ff1d87"), ("5.2.2.1b", "1a303b1c837b"), ("5.2.2.1d", "13425864b839"),
  ("5.2.2.1d1", "9e711a3ac10b"),
  ("5.2.2.2", "a83d934b9f07"), ("6.1.1", "dca811c72a9d"), ("6.1.1a", "85bbdc58c239"),
  ("6.1.1c", "3e2fa6ba9fdc"), ("6.1.1d", "07f82eaeab73"), ("6.1.1e", "ff6c35115da2"), ("6.1.2.1a", "b0e05d12e775"),
  ("6.1.2.1a1", "c5e6116c35e5"), ("6.1.2.1a3", "32a5049fdb6c"), ("6.1.2.2", "37270c5514ae"),
  ("6.1.2.2c", "f66cddab5e3d"), ("6.1.2.2d", "041718255847"), ("6.1.2.2e", "cb9b9f442830"),
  ("6.1.2.2f", "3279e22ebd31"), ("6.1.2.2g", "344c4b133721"), ("6.1.2.2g1", "8ba9a93f376e"),
  ("6.1.2.2g2", "5e3368a0b27c"), ("6.1.2.3", "ae5cacb61a7e"),
  ("6.1.2.3a", "4b25a4c5b92a"),
  ("6.1.2.3b", "0f9b631b9910"), ("6.1.2.3c", "229055eb4bd2"),
  ("6.2.1", "a3fd57ce40b3"), ("6.2.1a", "f96072f78279"), ("6.2.1b", "f891c1cf9def"),
  ("6.2.2d", "84c2462d6515"), ("6.3.1", "c5a277609cdf"), ("6.3.1.1", "4908f7100946"),
  ("6.3.1a", "72e724faeae6"), ("6.3.2.1", "96a8f337b1cd"), ("6.3.2.1c", "25874653a3c7"), ("6.3.2.3", "449e2c509b4d"),
  ("6.4.2", "e9cb0a9bfe0f"), ("6.4.2a", "b04161be5898"), ("6.4.2b", "c608139d4816"),
  ("6.4.2c", "799419bccd0e"), ("6.4.2d", "419615eb37e7"), ("6.4.2e", "9528c2ed2b03")]

/-- What says something beside its points. Everything else with points only introduces them, and stands in `introducing`. -/
def own : List String :=
  ["2.1.1.2", "2.2.2a", "2.3.5a", "2.6.2.2", "2.6.2.3", "2.6.3.1", "3.2.1h", "3.2.3.3", "3.3.2", "3.5.2.2", "3.6.3.3", "4.1.2.4", "4.2.2.1", "4.2.2.2",
   "4.3.2.3", "4.5.1e", "5.1.2.2d2", "5.2.2.1d", "6.1.2.1", "6.1.2.1a", "6.1.2.2g", "6.1.2.3", "6.2.1", "6.3.2.1",
   "1.3", "1.3.3", "1.4", "1.4.1", "1.4.2", "1.5", "1.5z", "1.6", "2.1.4", "2.5", "2.6.2", "2.7", "3.1.1", "3.1.3",
   "3.2.1", "3.2.3", "3.2.4", "3.4.4", "3.5.1", "3.5.3", "3.5.4", "3.6.1", "3.7.1", "3.7.2", "4.4.2", "4.4.3",
   "4.5.2", "5.1.1", "5.2", "5.2.2", "5.3.1", "5.3.2", "5.3.5", "6.1.1", "6.3.1", "6.4.1", "6.4.2", "6.5.2",
   "6.6.1", "7.2", "7.3", "7.3.2",
   -- Points that have points of their own, and a rule beside them.
   "1.4.2b", "3.2.1i", "2.1.1.6", "2.1.3.1", "2.1.4.2", "2.2.3a", "2.3.2", "2.3.7", "2.6.2.1", "3.1.1.3", "2.7.1.1", "2.7.1.2", "2.7.1.2b", "2.7.1.3", "2.7.1.3c", "2.7.2.1", "2.7.2.4", "2.7.2.6",
   "3.1.3.1", "3.1.3.2", "3.4.4c", "3.5.2.1", "3.7.2.1", "3.7.2.1d", "3.7.3.1", "4.1.1.1", "4.1.1.1b", "4.1.2.3", "5.3.1a", "5.3.2.1", "5.3.4.3", "5.3.5.1",
   "6.2.3b", "6.5.2.1", "6.5.2.2", "6.6.3.3"]

/-! Each line of the next four lists ends with the stamp of the clauses that it speaks of, as they read when it was written
(`stamp`). Where their text changes, the build fails as it does for a clause that is cited. -/

/-- What a section says beside its points, where that alone is meant and not what is below it. Read in full. -/
def headings : List (String × String × String) := [
  ("1.3", "the parser reads it, and the statement begins at its tree", "6b69005c6f44359a"),
  ("1.4", "the parser reads it, and the statement begins at its tree", "905c55efaefc52dd"),
  ("2.7", "type parameters", "daf6d6a9979728d4"), ("2.7.2.1", "type parameters", "b6f401b22945210f"),
  ("3.3.2", "functions of the engine with several signatures", "d3d0573c16964aa7"),
  ("6.1.2.1", "values that the host hands in", "b6c5395c103c4fef"),
  ("3.7.1", "narrowing, which comes from `None`, `is` and `match`", "7ba9820bbb84bda4")]

/-- What the slice does not have, by address with all below it. Each of these clauses was read in full, and none
speaks of a form in the slice. -/
def outside : List (String × String × String) := [
  ("1.1", "the parser reads it, and the statement begins at its tree", "383263afabf83b75"),
  ("1.2.1", "the parser reads it, and the statement begins at its tree", "3c8f46c4cd2aad7"),
  ("1.2.2", "the parser reads it, and the statement begins at its tree", "58a1b047ba0f4845"),
  ("1.2.3b", "the parser reads it, and the statement begins at its tree", "9d9e31cb486f9dc3"),
  ("1.2.3c", "the parser reads it, and the statement begins at its tree", "c3a9f814a2687a37"),
  ("1.2.3d", "`match` and accessors", "f8fd1f4cce78396b"),
  ("1.2.4", "lambdas", "586ca2fe683bfd38"),
  ("1.3.1b", "the grammar of chapter 1 refuses these names and heads; 27 programs tried", "80aa374076d54cd1"),
  ("1.3.1c", "the grammar of chapter 1 refuses these names and heads; 27 programs tried", "6e1cfc7480b8a4bb"),
  ("1.3.1d", "the parser reads it, and the statement begins at its tree", "d9d634fc5cd2b8b8"),
  ("1.3.2f", "the parser reads it, and the statement begins at its tree", "22e9fabcfe96f876"),
  ("1.3.2g", "the parser reads it, and the statement begins at its tree", "1f508beb99d44ee6"),
  ("1.3.2h", "the parser reads it, and the statement begins at its tree", "c840958a2c230ea7"),
  ("1.3.3", "the parser reads it, and the statement begins at its tree", "24587a20ffaa6f41"),
  ("1.4.1.1", "the parser reads it, and the statement begins at its tree", "c9e7228b6927a20c"),
  ("1.4.1.2b", "the parser reads it, and the statement begins at its tree", "dafa1d96fec6cadc"),
  ("1.4.1.2c", "methods of structs, which have no node; the parser keeps other members out", "54d5a351480a15d6"),
  ("1.4.1.2d", "interfaces", "eb3cf161f6319cd"), ("1.4.1.2e", "accessors", "5577f8663c0df0a0"),
  ("1.4.1.3b", "parameters that can be left out", "1e6e9ffa3d4c5ce3"),
  ("1.4.1.3c", "parameters that can be left out", "8881c4adc9887b53"), ("1.4.1.4a", "function types", "f9d70e3f34f934ed"),
  ("1.4.1.4b", "the parser reads it, and the statement begins at its tree", "181e8685182f99ff"),
  ("1.4.1.5", "type parameters", "541798de69d5b126"), ("1.4.2c", "node paths", "b0da59c58e0a7e40"),
  ("1.4.2d", "the parser reads it, and the statement begins at its tree", "bd4f7b7a7b9ea5e5"),
  ("1.4.2f", "type arguments in expressions", "d0fef9e7ba812183"), ("1.5b", "`await` and `e?`", "277ffbaaa994d5c6"),
  ("1.5c", "`is`", "26f402194d3cef19"), ("1.5d", "precedence, and that `**` does not follow `**`: the grammar of chapter 1 says both", "2418aa571dda3563"),
  ("1.5e", "precedence: the source's tree is the parser's", "ff084cd8fed4f2b"),
  ("1.5f", "precedence: the source's tree is the parser's", "3ca6b453f5ea6b25"),
  ("1.5g", "precedence: the source's tree is the parser's", "1e8aa882e4c13ccb"),
  ("1.5h", "precedence: the source's tree is the parser's", "be1f1e3736fa8bc8"),
  ("1.5i", "precedence: the source's tree is the parser's", "733ca51a1850c9ee"),
  ("1.5j", "precedence: the source's tree is the parser's", "f9e45d6e079efb5d"),
  ("1.5k", "precedence: the source's tree is the parser's", "8a782d703c5f612e"),
  ("1.5l", "precedence: the source's tree is the parser's", "ce8d5c4aa7933d4e"),
  ("1.5m", "precedence: the source's tree is the parser's", "9cecc4561df1b023"),
  ("1.5n", "precedence: the source's tree is the parser's", "a8992e516688c9e7"),
  ("1.5o", "precedence: the source's tree is the parser's", "e8fad87fbd84aecb"),
  ("1.5p", "precedence: the source's tree is the parser's", "c870597cce437882"),
  ("1.5q", "precedence: the source's tree is the parser's", "c9bca10ca5a51097"),
  ("1.5r", "precedence: the source's tree is the parser's", "185669f2c88f1ebb"),
  ("1.5s", "precedence: the source's tree is the parser's", "6217ad270c2fce16"),
  ("1.5t", "precedence: the source's tree is the parser's", "a638baa96c47cd2b"),
  ("1.5u", "precedence: the source's tree is the parser's", "eee0a5841e57d2f4"),
  ("1.5v", "precedence: the source's tree is the parser's", "a6df49d2d8baa6ee"),
  ("1.5w", "precedence: the source's tree is the parser's", "940c3734756228df"),
  ("1.5x", "precedence: the source's tree is the parser's", "7afb60ef9cfc6238"),
  ("1.5y", "precedence: the source's tree is the parser's", "697f02d4ff053079"),
  ("1.5z", "precedence: the source's tree is the parser's", "e4defd7f7fed12ce"), ("1.6", "patterns", "a83d39d12489f81b"),
  ("2.1.1.2e", "autoloads; the names of other files are in 2.1.1.2", "7b198212432482b2"),
  ("2.1.1.5", "abstract classes", "825545022664451f"), ("2.1.1.6", "type parameters", "8b9d258bf3b8e7ca"),
  ("2.1.2.3", "methods of structs", "ddc4ad1bb3601b22"), ("2.1.3", "interfaces", "8bb9f843333747f8"),
  ("2.1.4", "enums", "cea0cbd420f91c3b"), ("2.2.3a3", "vectors and other values of the engine", "3513ca0796418759"),
  ("2.2.3a5", "enums", "2022d84132619009"), ("2.2.4", "accessors", "301f6236a6aef194"),
  ("2.3.5a1", "`is` and `as`", "a8b4275b3bf2af72"), ("2.3.5a3", "classes as values", "75a0366aefe307c3"),
  ("2.3.5c", "autoloads", "923eb364073aa899"), ("2.3.6", "type parameters", "87f253a052182e21"),
  ("1.4.2b2", "classes as values, and `preload`", "2497bb24638aeed6"), ("2.3.2a", "lambdas", "860d5e1b649935f0"),
  ("2.3.7", "aliases", "514112831c44fcff"), ("2.4.5", "access by name", "2e2c52be17e24d46"),
  ("2.5a", "`@tool`", "f736dbcabef6cfe2"), ("2.5b", "`@icon`", "35c25cc622a7ebb2"),
  ("2.5c", "`@static_unload`", "9d1787ca04f61273"), ("2.5d", "`@parent` and `@owner`", "af14ce730b831bb"),
  ("2.5e", "`@abstract`", "7d71d94feceaf4ce"), ("2.5f", "`@readonly`", "26205cb87d743db5"),
  ("2.5j", "`@export`", "58131e0011a26136"), ("2.5k", "`@rpc`", "ecc5426bfb4352e5"),
  ("2.5l", "`@warning_ignore`", "9645e2fd22096b53"), ("2.6.1f2", "Result", "5546ba2511f0945a"),
  ("2.6.1f3", "Settled", "138df4f609736de7"), ("2.6.1f4", "errors and reasons as values", "47182d08d2eb68de"),
  ("2.6.1h", "functions, signals and tasks as values", "dc225f39903e0201"),
  ("2.6.2.1", "functions and signals as values", "4709f0a5bda3faf8"), ("2.6.2.2b", "interfaces", "61fe0b874a795fe7"),
  ("2.6.2.2c", "scenes", "b87a10a6e1fe96ae"), ("2.6.2.2d", "type parameters", "4cb3cebc73ad4b60"),
  ("2.6.2.3c", "functions as values", "8c1a82e4f089b3a1"), ("2.6.3.1a", "async functions", "1170ce1733807d53"),
  ("2.6.3.1d", "type parameters", "28a36279386e3a49"), ("2.6.3.2b", "interfaces", "2ae9853325433f48"),
  ("2.6.3.2c", "functions that the engine calls", "94e4e79a63b2cfa6"), ("2.6.3.4", "interfaces", "8cd5eef26d419158"),
  ("3.1.1.2b", "enums", "f7ba24b8dd70dfc6"), ("3.1.1.3c", "type parameters", "a0d458adca7da9da"),
  ("3.1.1.3d", "type parameters", "7d1aae820440487b"), ("3.1.1.4", "Result and Settled", "349ea4f08a447f5"),
  ("3.1.1.2d", "matrices", "2d09702b0895bf41"), ("3.1.2a", "`T(e)`", "fa20b82f74148860"), ("3.1.2b", "`T(e)`", "e7976782ebcdc88b"),
  ("3.1.2c", "`T(e)`", "94c61d83c3c24251"), ("3.1.2e", "encoding as data", "f6a05eca59f258c8"),
  ("3.1.2f", "`Array(e)`", "13061b052a1617ce"), ("3.1.2g", "`T.try_from`", "828f49410a0d0636"),
  ("3.1.3", "`is` and `as`", "4de065143634cc85"), ("3.2.1f", "`a if c else b`", "c0241946fa0846e7"),
  ("3.2.1g2", "`Some(e)`", "4798c16356f84792"), ("3.2.1g3", "Result", "955ccff225ba9140"),
  ("3.2.1h2", "lambdas", "b5842505cc8d03b0"), ("3.2.2e", "lambdas", "79ccb1279b9111c8"),
  ("3.2.3.4", "literals with objects of several classes", "b087f4a62797ff5e"),
  ("3.2.3.5", "tasks and functions", "3836062f7150484f"), ("3.2.4c", "`for`", "f5f4dc64d9b1f42d"),
  ("3.2.4d", "formats", "db7437cb92afd337"), ("3.2.4e", "function values", "f420e83cb4465500"),
  ("3.2.4f", "tasks", "e5369652a2264405"), ("3.2.4i", "`for`", "cd45e0d1bca7bc2a"), ("3.2.4j", "`for`", "d9a9d41c7d3cc855"),
  ("3.3.1b", "function values", "4dc9b96d50f64d5c"), ("3.3.1c", "function values", "1d7fd517f564dd90"),
  ("3.3.1d", "function values", "7d6c94b23559f62a"),
  ("3.3.2a", "functions of the engine with several signatures", "3a7900c309b729cc"),
  ("3.3.2c", "functions of the engine with several signatures", "c7bfc53908624d40"),
  ("3.3.3", "function values", "93ac4c1eb3979793"), ("3.3.4", "function values", "53584c4b74889f61"),
  ("3.3.5", "lambdas", "c278774e9f279d46"), ("3.5.1b", "vectors", "41f997e0b32f7a82"),
  ("3.5.1e4", "`in`", "185b808c07c7ae23"), ("3.5.1e6", "`a if c else b` and `Some(e)`", "e4c10f2ad0ca645c"),
  ("3.5.2.1", "methods of `T?` and Result", "868e6bd1190603e2"),
  ("3.5.3a", "constants of the engine", "b1b5b7724f663d25"), ("3.5.4", "type parameters", "bd1faaab7a680a29"),
  ("3.6.1.1", "encoding as data", "882e16e03105210b"), ("3.6.1.2", "type parameters", "6c46c764092c072c"),
  ("3.6.1.3", "type parameters", "4733238402d3ec87"), ("3.6.1d", "encoding as data", "55c1eae2c15d1b9a"),
  ("3.7.1.2", "narrowing, which comes from `None`, `is` and `match`", "7ab90b1883208db3"),
  ("3.7.1.3", "function values", "7dd31f5873d5bccc"),
  ("3.7.1.4", "narrowing, which comes from `None`, `is` and `match`", "fe6596c0f92ccee"),
  ("3.7.1.5a", "branches; a body of the slice is one block", "ffe38ea2b655af00"),
  ("3.7.1.5c", "branches; a body of the slice is one block", "53273c2643019869"),
  ("3.7.1.5d", "branches; a body of the slice is one block", "1cdc6664d9a828b5"),
  ("4.1.1.1b2", "methods of `T?`", "f03a191b9f0baafd"),
  ("4.1.1.2b", "`e?`", "7bdc5df25182fff7"), ("4.1.1.3", "`assert`", "dfc487d3c75270fd"),
  ("4.1.2.3a", "a collection that yields", "512f685c754784e4"),
  ("4.2.2.1a", "`free` in a program; the outside can free", "c793700f5428fcdb"),   ("4.2.3", "function values", "e1f117367428c835"),
  ("4.3.1.1d", "`match` and `for`", "8ca4c31d399058f5"), ("4.3.1.2c", "`for`", "fb5526cbbd7cb15c"),
  ("4.4.2g", "tasks, signals, functions", "5e7c6fc5548121b6"),
    ("4.5.1f1", "callbacks", "f815160c7fdeb0e6"), ("4.5.2", "`for`", "269ce2624665bdaf"),
  ("4.5.3", "`match`", "b8900b75ab0b006"), ("5.1.2.2b3", "scenes", "79f4a396fcbe0f78"),
  ("5.1.2.2d2b", "scenes", "5cb3f1bf06061f04"), ("5.1.2.2d4", "scenes", "b3760f0835d2a758"),
  ("5.2.2.1c", "tasks", "84f071935f77fea1"), ("5.2.2.1d2", "tasks", "6c4de99c59a6a77d"),
  ("5.2.2.3", "threads", "e218cdc0b4daeb34"), ("6.1.1b", "enums", "5572fcb4de7edd"),
  ("6.1.1f", "functions as values", "b412a96903ef7202"), ("6.1.1g", "signals", "1fcb1b9a396ced26"),
  ("6.1.2.1a2", "values that the host hands in", "bb0c39ec00f5f69a"),
  ("6.1.2.1b", "values that the host hands in", "e60e939a4edb1428"),
  ("6.1.2.1c", "values that the host hands in", "b6f640af6799320a"),
  ("6.1.2.1d", "values that the host hands in", "ccd47488fca9a548"),
  ("6.1.2.2a", "values that the host hands in", "2136d2266bde49e5"),
  ("6.1.2.2b", "values that the host hands in", "24f7187dc63d23dd"),
    ("6.2.1c", "async functions and functions that the engine calls", "793ec7b8113f79c1"),
  ("6.2.2a", "objects from the engine; no property of the slice gives one", "a0569365d59fe1ce"),
  ("6.2.2b", "functions of the engine", "4a864377b8f38a22"), ("6.2.2c", "functions of the engine", "53872e42f4af8150"),
  ("6.2.2e", "narrow enum-backed properties of the engine", "a93ff6e509e36a85"),
  ("6.2.3", "`free` and `try_`", "8cbc581b763220d"), ("6.3.1.2", "`@export`", "969e532ee681c5e6"),
  ("6.3.1.3", "`@rpc`", "80faf067cc90cd7a"), ("6.3.1.4", "functions that the engine calls", "9c47ba26e827c1f5"),
  ("6.3.1b", "scripts put on an object", "6f5185dc97426ce3"), ("6.3.1c", "the editor", "1c51bfaa5e8cb28f"),
  ("6.3.1d", "access by name", "b56ea7692c4d546f"),
  ("6.3.2.1a", "access by name; a step of a case enters its function directly", "5205d9c9079ef17a"),
  ("6.3.2.1b", "access by name", "c0257b73231204f4"), ("6.3.2.1d", "access by name", "9c02a628e87ee244"),
  ("6.3.2.1e", "access by name", "9382bd5bb1f3a2e8"), ("6.3.2.1f", "access by name", "23fb5b45c5f2402d"),
  ("6.3.2.1g", "access by name", "e211bbccc4713975"), ("6.3.2.1h", "access by name", "22b53d77a429db3b"),
  ("6.3.2.2", "what the engine is told of a method", "290d40781c3e7924"),
  ("6.3.3", "functions as values", "4a7d1bd8fc131da1"),
  ("6.3.4", "signals", "78915ae07aeb7799"), ("6.4.1", "`Variant(e)` and `T.try_from`", "26a86e63185be684")]

/-- What only introduces its points. Where it comes to read differently, the build fails. -/
def introducing : List (String × String) := [
  ("1.2.3", "51acfde79b0bd39a"), ("1.4.1.2", "e0a3e5d006ccbb30"), ("2.3.3", "db064ba4c0ec7483"), ("2.3.5", "79be10b0a5939d31"),
  ("2.4.1", "25226242d3d7c9f4"), ("2.6.1f", "c812aa3578568afc"), ("2.6.3.3", "3a6568c2548d088d"),
  ("3.1.1.2", "2e23c7fcf4b548a5"),
  ("3.2.1g", "65afd9ae5e55f943"), ("3.3.1", "36d4d9b58d936d1f"), ("3.5.1e", "b3cd3a6fdc6f99b6"), ("3.7.1.5", "93a65ce6dcb98014"),
  ("4.1.1.2", "9bb973de9ca7c15f"), ("4.1.3.2", "2b476aa21e7d80d4"), ("4.3.1.1", "93192e0e6bdf8050"),
  ("4.3.1.2", "cbf09fe20a5f0bd2"), ("4.4.4.1", "4e5cf22619ff72d2"), ("4.4.4.2", "d8549d8d0f2c8a7f"),
  ("4.5.1f", "550ba1ff57e858ce"), ("5.1.2.2b", "4d715a3af84e93fc"), ("5.1.2.2d", "a17f2e8717e7da12"),
  ("6.2.2", "4451eed536db43b9")]

/-- The same by the subject of the section and the first words of each clause alone. -/
def unread : List (String × String × String) := [
  ("2.7.1", "type parameters", "b3e578f73358be17"), ("2.7.2.1b", "type parameters", "c8d197f32b04cd62"),
  ("2.7.2.1c", "type parameters", "54197be5752a1fff"), ("2.7.2.2", "type parameters", "46ff2c958c728179"),
  ("2.7.2.3", "type parameters", "48456ae46207adbd"), ("2.7.2.4", "type parameters", "71622867087f4e1c"),
  ("2.7.2.5", "type parameters", "7213a68180a1ede6"), ("2.7.2.6", "type parameters", "20b48ceefbd2182a"),
  ("2.7.2.7", "type parameters", "28935e2b943b8c04"), ("2.7.3", "type parameters", "eb7e75cac77ffbb8"),
  ("3.4", "signals and tasks", "b038128ba2128fc1"), ("3.7.2", "`match`", "7bf845623cb7b906"),
  ("3.7.3", "`for`", "384113027873420d"), ("3.8", "`match`", "520ebac6e6a6fcd8"), ("5.3", "tasks", "bc5a5ff9098d4eb4"),
  ("6.5", "`@export`", "7c034d89fbdc3c60"), ("6.6", "scenes and the project", "8aa525b687502edc"),
  ("7", "tools and migration", "dcaf14307243705e")]

/-- Clauses that speak of a form in the slice and that nothing states. Printed with every build. -/
def behind : List (String × String × String) := [
  ("1.4.2b1", "that no constant key stands twice in a dictionary", "a5328aa2624933bb"),
  ("3.2.1i", "that a whole number which is written is a `float` in the place of one, without a conversion", "68de7716ebc325e0"),
  ("6.1.2.3d", "a key `None` that the outside has written as an object without a number: `World` has no such object", "ff3bf730d06905f0")]

/-- Clauses that something cites, and what of them is not stated. -/
def missing : List (String × String) := [
  ("1.2.3a", "the bodies of anything but a function"), ("1.3.2c", "how a number is written, which the parser reads"),
  ("1.3.2d", "how a number is written, which the parser reads"), ("1.3.2e", "how a text is written, which the parser reads, and which characters have to be escapes"),
  ("1.4.1", "interfaces, enums, signals, accessors, `implements`, `async`, type parameters and arguments of annotations"),
  ("1.4.1.2a", "that an empty body needs `pass`, and that a string alone ends its line"),
  ("1.4.1.2f", "interfaces, `@abstract`, and that any other function needs a body, for which a text is enough"),
  ("1.4.1.3a", "parameters that can be left out, and `:=` beside a type"), ("1.4.1.4", "the types of functions"),
  ("1.4.1.4c", "type arguments of classes of the program"),
  ("1.4.2", "`if`, `for`, `match`, `break`, `continue`, `assert`, a `const` in a function, and annotations of a statement"),
  ("1.4.2a", "node paths, lambdas, and type arguments behind `super`"),
  ("1.4.2b", "that one dictionary does not mix the two ways to write a key"), ("1.4.2e", "enums and scenes"),
  ("1.5", "how operators group, which the parser decides"), ("2.1.1.2", "autoloads"),
  ("2.1.1.2a", "the names of the engine are those of the pinned API"), ("2.1.1.3", "a base by its path, interfaces and type parameters"),
  ("2.1.2.1", "methods of structs"), ("2.2.1", "interfaces, signals and enums"), ("2.2.2a", "signals and enums"), ("2.2.2a1", "`new` in an interface"), ("2.2.2a4", "signals and enums"),
  ("2.2.2b", "`async`, `@abstract` and type parameters, and `_init` as a value"), ("2.2.3a4", "packed arrays of vectors and colours"),
  ("2.2.3c", "when the first value is worked out, and `@export`"), ("2.3.1", "a `const` in a function"),
  ("2.3.2", "lambdas, loops, `match`, and parameters that can be left out"), ("2.3.3a", "all but `print`, `str` and `len`"),
  ("2.3.3b", "captures, autoloads, and constants and enums of the engine"), ("2.3.3c", "aliases, autoloads and type parameters"),
  ("2.3.5a", "`preload`"), ("2.3.5a2", "`preload`"), ("2.3.5b", "static members of the engine's classes"), ("2.4.1a", "signals"), ("2.4.1b", "`C.new` as a value"),
  ("2.4.2", "interfaces and enums"), ("2.4.3", "signals, enums, interfaces and type parameters"), ("2.5", "arguments of annotations"),
  ("2.5h", "when the first value is worked out"), ("2.5i", "signals"), ("2.6.1a", "`Task[void]` and `Settled[void]`"),
  ("2.6.1c", "`RID`, vectors and the other mathematical values, `Callable` and `Signal`"),
  ("2.6.1d", "interfaces, scenes and weak references"), ("2.6.1e", "enums"), ("2.6.1g3", "packed arrays of vectors and colours"),
  ("2.6.2.2a", "interfaces"), ("2.6.2.3b", "Result, Task and Settled"), ("2.6.2.3d", "parameterized types of the program"),
  ("2.6.3.1b", "parameters that can be left out"), ("2.6.3.1", "async functions"), ("2.6.3.1c", "arguments behind the last parameter"),
  ("2.6.3.2a", "signals, and functions that the engine calls"), ("2.6.3.2d", "interfaces, enums, functions and tasks"),
  ("2.6.3.2e", "a method as a value, accessors, closures and parameters that can be left out"), ("2.6.3.3a", "accessors, closures, and parameters that can be left out"),
  ("2.6.3.3b", "`@abstract`, and functions of the engine"), ("2.7.2.1a", "type parameters of the program"),
  ("3.1.1", "waits that give nothing, and lambdas"), ("3.1.1.2a", "vectors and rectangles"),
  ("3.1.1.2c", "a path of the outside with a `/` in one of its names"), ("3.2.3.3", "matrices"),
  -- The checker counts no layer of a `Variant` yet, and neither do these definitions.
  ("3.1.1.3", "the layer that a `Variant` has of its own"), ("3.1.1.3a", "the layer of a `Variant`"), ("3.1.1.3b", "the layer of a `Variant`"),
  ("3.2.3.6", "the layer of a `Variant`"), ("4.4.2f", "the layer of a `Variant`"), ("3.1.1.5", "`Callable` and `Signal`"),
  ("3.1.2d", "`Array(p)`, and a packed array of anything but a literal"),
  ("3.2.1", "conditional expressions, `Some`, `Ok` and the like, `as`, and a literal that is made as another one"), ("3.2.1a", "enums"), ("3.2.1b", "`match`"),
  ("3.2.1e", "`callv` and `for`"), ("3.2.2b", "interfaces, and parameters that can be left out"),
  ("3.2.2c", "lambdas, interfaces, parameters that can be left out, and arguments behind the last parameter"),
  ("3.2.2d", "interfaces and accessors"), ("3.2.2f", "loops and branches"), ("3.2.3", "conditional expressions and lambdas"),
  ("3.2.3.1", "`Some(e)`, and the layer of a `Variant`"), ("3.2.3.2", "Result"), ("3.2.3.3a", "enums"), ("3.2.3.3b", "vectors and rectangles"),
  ("3.2.4", "`for`, formats, calls and tasks"), ("3.2.4a", "`in`"), ("3.2.4h", "`for`, `in` and formats"),
  ("3.3.1a", "function values, and parameters that can be left out"),
  ("3.3.2b", "all but an array literal in the constructor of a packed array"), ("3.5.1", "enums"), ("3.5.1a", "vectors and matrices"),
  ("3.5.1c", "enums"), ("3.5.1d", "`if`, `when`, `assert` and conditional expressions"),
  ("3.5.1e1", "a literal beside one that has no type by itself"), ("3.5.1e2", "enums, interfaces, `Callable` and `Signal`, and the layer of a `Variant`"), ("3.5.1e3", "enums, Result and values of the engine"), ("3.5.1e5", "formats"),
  ("3.5.2.2a", "`pick_random`, and methods that take a function"), ("3.5.2.2c", "`filter` and `map`"),
  ("3.5.2.2d", "packed arrays of vectors and colours"), ("3.5.3", "all but `print`, `str` and `len`"),
  ("3.5.3b", "all but `print`, `str` and `len`"), ("3.5.3c", "all but the names of the functions"),
  ("3.5.5.1", "loop variables, accessors, captures, methods of structs, and enums as dictionaries"),
  ("3.5.5.2", "interfaces, and properties that cannot be written"), ("3.5.5.3", "an option that is known to have a value"),
  ("3.6.1", "enums and type parameters"), ("3.6.1b", "enums and Result"), ("3.6.1c", "enums and Result"),
  ("3.6.1e", "what the engine then finds in such a dictionary"), ("3.6.2", "enums, Result and type parameters"),
  ("3.6.3.1", "`preload`, constants of the engine, conditional expressions, and the default that `resize` makes of a struct"),
  ("3.6.3.2", "enums and paths of `preload`, and which values are known when the program is compiled"),
  ("3.6.3.3a", "enums, Result, vectors and preloaded scripts"), ("3.6.3.3b", "preloaded resources"),
  ("3.7.1.1", "branches, loops and captures"), ("3.7.1.5b", "`break`, `continue`, and an option that is known to have a value"),
  ("4.1.1.1b", "a function value that is called"), ("4.1.1.1b1", "`callv`, parameters that can be left out, and arguments behind the last one"),
  ("4.1.1.2a", "`a if c else b`"),
  ("4.1.2.2", "accessors, and callbacks of methods of containers"), ("4.1.3.1a", "what a report says besides the kind and the place"),
  ("4.1.2.3", "`for`, and methods that take a function"),
  ("4.1.2.3b", "searches with a function, and storage that crosses to the host and is shared"),
  ("4.1.3.1b", "tasks, and checks of the host that have no expression"),
  ("4.1.3.1d", "tasks, signals, calls by name, function values, accessors and parameters that can be left out"),
  ("4.1.3.2b1", "accessors, closures and tasks"), ("4.1.3.2b3", "parameters that can be left out, `bind`, methods as values and tasks"),
  ("4.2.1a", "enums, Result, Settled and what waits for a signal"), ("4.2.1c", "interfaces, tasks, functions and signals"),
  ("4.2.2.1", "interfaces"), ("4.2.2.2", "interfaces, methods as values and signals"),
  ("4.2.2.2a", "interfaces, functions as values and signals"), ("4.2.2.2b", "interfaces, `is` and `as`"),
  ("4.2.2.2c", "a wait in the notification, and `cancel_free`"), ("4.3.1.1c", "`if`, `match`, `when` and `for`"),
  ("4.3.1.2d", "`break`, `continue`, `?`, and arguments behind the last parameter"), ("4.3.1.2e", "the children of a task that ends"),
  ("4.3.1.3", "what a closure captures"), ("4.3.1.4", "enums, what waits for a signal, closures and `bind`"), ("4.3.2.1", "`?`"),
  ("4.3.2.2c", "an option that is known to have a value"), ("4.3.2.2d", "interfaces, and an option that is known to have a value"),
  ("4.3.2.3", "interfaces and getters"), ("4.3.2.3a", "interfaces and getters"), ("4.3.2.3b", "interfaces"), ("4.3.2.3c", "a method as a value"),
  ("4.4.2b", "an object of number zero, and the layer of a `Variant`"), ("4.4.2h", "enums and Result"), ("4.4.3.3", "that `hash()` gives such a value"),
  ("4.4.4.2a", "`for`"), ("4.5.1a", "a character of a text, and the parts of what is no whole-number vector"),
  ("4.5.1d", "resources of a class of the program in `duplicate_deep`, and one in a container that is a key"),
  ("4.5.1e", "`shuffle` and `sort_custom`"), ("4.5.1f2", "`find_custom`, `rfind_custom` and `bsearch_custom`"), ("4.5.1f3", "`in`"),
  ("5.1.1", "accessors, and methods as values"), ("5.1.1.1", "accessors"), ("5.1.1.2", "when the group runs"),
  ("5.1.1.3", "exported properties"), ("5.1.2.1", "enums"), ("5.1.2.2a", "scenes"), ("5.1.2.2c", "accessors, and properties of the engine"),
  ("5.1.2.2d1", "accessors"), ("5.1.2.2d2", "scenes, exported fields and branches"),
  ("5.1.2.2d3", "scenes"), ("5.2", "type parameters"),
  ("5.2.1a1", "`C.new` as a value"), ("5.2.1a2", "static accessors"),
  ("5.2.1a3", "a static method as a value, and parameters that can be left out"), ("5.2.1b", "`is` and `as`, `preload`, and the editor"),
  ("5.2.2", "other threads"), ("5.2.2.1a", "tasks"), ("5.2.2.1b", "tasks"), ("5.2.2.1d", "other threads"), ("5.2.2.1d1", "a task that is cancelled"),
  ("6.1.1", "what the values do on their way"), ("6.1.1a", "what the values do on their way"),
  ("6.1.1c", "what the values do on their way"), ("6.1.1d", "what the values do on their way"),
  ("6.1.1e", "what the values do on their way"), ("6.1.2.1a", "enums, `T?` and values of the engine"), ("6.1.2.1a1", "`try_from`, `for`, calls by name, and a packed array from a bare one"), ("6.1.2.1a3", "`is` and `as`"),
  ("6.1.2.2c", "interfaces"), ("6.1.2.2d", "interfaces"), ("6.1.2.2e", "containers that come in, or go into a container behind a bare one"),
  ("6.1.2.2f", "objects of another class, enums and functions"), ("6.1.2.2g2", "`is` and `as`"),
  ("6.1.2.3b", "keys that were freed, functions and signals"), ("6.2.1", "all but the classes and properties of the slice"),
  ("6.2.1a", "singletons, methods and static members"), ("6.2.1b", "results and callbacks of the engine's methods"),
  ("6.2.2d", "all but the one narrow property of the slice"), ("6.3.1", "an override that opens another signature"),
  ("6.3.1.1", "signals and type parameters"), ("6.3.2.1", "calls by name, accessors, and parameters that can be left out"),
  ("6.3.2.1c", "all but the names of the functions"), ("6.3.2.3", "all but the two notifications at the end of an object"),
  ("6.4.2", "formats"), ("6.4.2a", "enums, vectors and the other values of the engine"), ("6.4.2b", "Result and Settled"),
  ("6.4.2c", "enums and signals"), ("6.4.2d", "functions, signals and tasks"), ("6.4.2e", "enums")]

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

/-- What the clauses of a line read, as one number: the address and fingerprint of each, by FNV-1a. `alone`: without what is below. -/
def stamp (alone : Bool) (a : String) : String :=
  let those := rules.filter fun (b, _) => if alone then a == b else covers a b
  let sum := (String.join (those.map fun (b, print) => b ++ print)).toUTF8.foldl (init := (0xcbf29ce484222325 : UInt64)) fun h b =>
    (h ^^^ b.toUInt64) * 0x100000001b3
  String.ofList (Nat.toDigits 16 sum.toNat)

/-- The checks that run with every build. -/
def checks : List String := [include_str "Trial.lean", include_str "Refused.lean", include_str "Counted.lean",
  include_str "Hosted.lean", include_str "LeftOut.lean", include_str "Waits.lean", include_str "Reentry.lean"]

/-- The clauses that speak of a form in the slice and that no check names, by section. The build holds this list to the checks.
To name a clause is little: it does not say that the check would notice each mistake in it. -/
def untried : List (String × List String) := [
  ("1.2", ["1.2.3a"]),
  ("1.3", ["1.3.2a", "1.3.2b", "1.3.2d", "1.3.2e"]),
  ("1.4", ["1.4.1.2a", "1.4.1.2f", "1.4.1.3a", "1.4.1.4c", "1.4.2", "1.4.2a", "1.4.2b1", "1.4.2e"]),
  ("1.5", ["1.5a"]),
  ("2.1", ["2.1.1.2a", "2.1.1.2b", "2.1.1.2c", "2.1.1.2d", "2.1.1.4", "2.1.2.2", "2.1.2.4"]),
  ("2.2", ["2.2.1", "2.2.3a1", "2.2.3a4", "2.2.3b", "2.2.3c"]),
  ("2.3", ["2.3.1", "2.3.2", "2.3.5a", "2.3.5a2", "2.3.5b", "2.3.5d"]),
  ("2.4", ["2.4.1b", "2.4.1c", "2.4.2", "2.4.4"]),
  ("2.5", ["2.5", "2.5g", "2.5h"]),
  ("2.6", ["2.6.1b", "2.6.1c", "2.6.1d", "2.6.1e", "2.6.1f1", "2.6.1g1", "2.6.1g2", "2.6.1g3", "2.6.2", "2.6.2.2", "2.6.2.3", "2.6.3.1", "2.6.2.2a",
    "2.6.2.3a", "2.6.2.3b", "2.6.2.3d", "2.6.3.1b", "2.6.3.1c", "2.6.3.3c"]),
  ("2.7", ["2.7.2.1a"]),
  ("3.1", ["3.1.1.1", "3.1.1.2a", "3.1.1.3", "3.1.1.3b", "3.1.2d"]),
  ("3.2", ["3.2.1", "3.2.1c", "3.2.1d", "3.2.1e", "3.2.1g1", "3.2.1h", "3.2.1i", "3.2.1i1", "3.2.1i2", "3.2.1i3", "3.2.1j", "3.2.2a", "3.2.2b", "3.2.2c",
    "3.2.2d", "3.2.2f", "3.2.3", "3.2.3.1", "3.2.3.2", "3.2.3.3", "3.2.3.3a", "3.2.3.3b", "3.2.3.3c", "3.2.3.6", "3.2.4a",
    "3.2.4b", "3.2.4g"]),
  ("3.3", ["3.3.2b"]),
  ("3.5", ["3.5.1a", "3.5.1e1", "3.5.1e3", "3.5.1e5", "3.5.2.2c", "3.5.3",
    "3.5.3b", "3.5.5.1", "3.5.5.2", "3.5.5.3"]),
  ("3.6", ["3.6.1", "3.6.1a", "3.6.1b", "3.6.1c", "3.6.1e", "3.6.3.3", "3.6.3.3a", "3.6.3.3b"]),
  ("3.7", ["3.7.1.1", "3.7.1.5b"]),
  ("4.1", ["4.1.1.1a", "4.1.1.1c", "4.1.1.1d", "4.1.1.2a", "4.1.2.3b", "4.1.3.1c", "4.1.3.2b1", "4.1.3.2b2",
    "4.1.3.2b3"]),
  ("4.2", ["4.2.1a", "4.2.1c", "4.2.1d", "4.2.2.1", "4.2.2.2"]),
  ("4.3", ["4.3.1.1a", "4.3.1.2a", "4.3.1.2e", "4.3.2.2b", "4.3.2.3", "4.3.2.3a", "4.3.2.3c"]),
  ("4.4", ["4.4.1b", "4.4.1e", "4.4.2c", "4.4.2d", "4.4.2e", "4.4.2f", "4.4.3", "4.4.3.1",
    "4.4.3.2", "4.4.4.1a", "4.4.4.2a", "4.4.4.2b"]),
  ("4.5", ["4.5.1b", "4.5.1c", "4.5.1e2", "4.5.1e3", "4.5.1f2"]),
  ("5.1", ["5.1.1.1", "5.1.1.2", "5.1.1.3", "5.1.2.2b1", "5.1.2.2c", "5.1.2.2d1", "5.1.2.2d2a"]),
  ("5.2", ["5.2", "5.2.1a1", "5.2.1a2", "5.2.1b", "5.2.2", "5.2.2.1a", "5.2.2.1b", "5.2.2.1d", "5.2.2.1d1", "5.2.2.2"]),
  ("6.1", ["6.1.1", "6.1.1a", "6.1.1c", "6.1.1d", "6.1.2.1a1", "6.1.2.2g", "6.1.2.3", "6.1.2.3a", "6.1.2.3b", "6.1.2.3d"]),
  ("6.2", ["6.2.1a", "6.2.1", "6.2.1b"]),
  ("6.3", ["6.3.1", "6.3.1.1", "6.3.2.1"]),
  ("6.4", ["6.4.2", "6.4.2a", "6.4.2b", "6.4.2c", "6.4.2d", "6.4.2e"])]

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
  for (alone, line) in headings.map ((true, ·)) ++ lists.flatten.map ((false, ·)) do
    let now := stamp alone line.1
    if now != line.2.2 then
      wrong := s!"§{line.1} ({line.2.1}) reads differently now. Read it again, then write {now} for {line.2.2} in its list" :: wrong
  let listed (a : String) := (headings.any (·.1 == a)) || lists.any (·.any (covers ·.1 a))
  let states (a : String) := cited.any (·.1 == a)
  for a in clauses do
    if !states a && !listed a then wrong := s!"§{a} is cited by no definition and stands in no list" :: wrong
    if states a && listed a then wrong := s!"§{a} stands in a list, and is cited by {by_ a}" :: wrong
  for a in rules.map (·.1) do
    if !clauses.contains a && !states a && !listed a then match introducing.lookup a with
      | none => wrong := s!"§{a} has points, and neither `own` nor `introducing` says what it is: {stamp true a}" :: wrong
      | some read => if stamp true a != read then
        wrong := s!"§{a} introduced its points alone, and reads differently now. Read it again, then write {stamp true a} for {read}" :: wrong
  for (a, _) in introducing do
    if states a || own.contains a || listed a || (rules.lookup a).isNone then wrong := s!"`introducing` has {a}, which is no such clause" :: wrong
  for (a, _) in headings ++ lists.flatten do
    unless clauses.any (covers a) do wrong := s!"a list has {a}, which is no clause of docs/spec" :: wrong
  for (a, _) in missing do
    unless states a do wrong := s!"`missing` has {a}, which nothing cites" :: wrong
  let tried := (checks.flatMap fun text => citations (text.replace "§\"" "§")).eraseDups
  let slice := clauses.filter fun a => states a || behind.any (covers ·.1 a)
  let gaps := untried.flatMap (·.2)
  for a in slice do
    if !tried.contains a && !gaps.contains a then wrong := s!"§{a} is named by no check, and is missing in `untried`" :: wrong
  for a in gaps do
    if tried.contains a || !slice.contains a then wrong := s!"`untried` has {a}, which a check names, or which is not of the slice" :: wrong
  unless wrong.isEmpty do logError ("\n".intercalate wrong.reverse)
  let under (l : List (String × String × String)) := (clauses.filter fun a => !states a && l.any (covers ·.1 a)).length
  let open_ := ", ".intercalate (behind.map (·.1))
  logInfo s!"{clauses.length} clauses: {(clauses.filter states).length} cited, {(clauses.filter fun a => missing.any (·.1 == a)).length} of these in part; {under outside + headings.length} outside by reading, {under unread} by first words; {under behind} not stated: {open_}. Checks name {slice.length - gaps.length} of the {slice.length} that speak of the slice"

run_cmd check

end Meaning.Clauses
