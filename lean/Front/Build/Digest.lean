module

public import CoreK.Text
public import KArtifact.Codec
meta import KArtifact.Codec
meta import CoreK.Text

public section

namespace Front.Build

/-- The fingerprint of a text, as a program writes one: 16 hexadecimal digits. -/
def digest (text : String) : String := ((CoreK.hexBits (KArtifact.fnv64 text.toUTF8 0)).drop 2).copy

#guard digest "" == "cbf29ce484222325"
#guard (digest "a").length == 16 && digest "a" != digest "b"

end Front.Build
