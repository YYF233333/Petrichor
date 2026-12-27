module

public import Front.Scene.Facts
public import Front.Scene.Wire

/-
Scenes, resources and autoloads for a build (§6.6):

- `Front.Scene.Model` is what C++ hands over, each file by itself, and `Front.Scene.Wire` the bytes of it.
- `Front.Scene.Open` puts the files of a scene together as the engine opens it.
- `Front.Scene.Stored` gives what a file stores as the checks take it (`Front.Saved`).
- `Front.Scene.Facts` answers what the front end asks about all of them (`Front.Fact`).

The rules of the language about scenes are in `Front.Check.Scene` and `Front.Check.Engine`.
-/
