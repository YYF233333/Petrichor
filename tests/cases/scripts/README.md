# Scripts from projects, with Godot as the judge

Each `NAME.pet` here is a script of 100 to 270 lines, most of it from a Godot
project. `gdscript/NAME.gd` is the same script in GDScript. What the case in
`NAME.pet` shows is what Godot 4.8 (`6b1d9928d`) prints for the GDScript text.
Nobody worked it out from the specification. So a difference is a mistake of the
compiler, of the `.pet` text, or a place where the two languages part.

`python tests/cases/godot.py GODOT WORK` runs the GDScript texts again and
compares.

On 2026-12-23 a model of another maker, `gpt-6.3-astra`, worked out all 13 from
the specification alone (`558356b1`), without the results and without the
GDScript texts. Its 151 lines are the same as Godot's, and it refused no line of
the scripts.

In both files the lines at the top are the project's, unchanged in the `.gd`
file except for spaces at the ends of lines. Below them, under headings of their
own, stand what takes the place of classes from other files, and the calls. The
`.pet` text has only the changes that the language asks for, also where the
original could be shorter.

`skelesave` has a function `deserialize` that never ends in the original. It is
not called.

## Sources

All projects have the MIT License. The links show the file at the commit that
the lines are from.

| Script | File | Copyright (c) |
|---|---|---|
| `bbcode_parser` | [drda_generator](https://github.com/PastelPigeon/drda_generator/blob/8af83474dfbdc1dcc5e74ba294841f3b47a67a15/generator/scripts/helpers/string/bbcode_parser.gd) | 2025 prototype |
| `color_matrix` | [gdanimate](https://github.com/cherrythecool/gdanimate/blob/8c29f12d366ee114a4f4263435a29299071393ce/formats/texture_atlas/color_matrix.gd) | 2026 cherrythecool |
| `data_path_parser` | [GodotUIFramework](https://github.com/Liweimin0512/GodotUIFramework/blob/40aec5a09365ccfde221fc02c30e2dbf0635e271/source/core/data/data_path_parser.gd) | 2025 GodotUIFramework Contributors |
| `inventory` | [godot-tiny-mmo](https://github.com/SlayHorizon/godot-tiny-mmo/blob/f4ed04f20963c3285117e58b1149fa1117658d3c/source/common/gameplay/items/inventory.gd) | 2025-2026 slayhorizon |
| `median_cut` | [godot-gdgifexporter](https://github.com/jegor377/godot-gdgifexporter/blob/76bd1f8b3f47ffe977a20673c13a0e16de7c5e61/gdgifexporter/quantization/median_cut.gd) | 2020 Igor Santarek |
| `number_utils` | [TakinGodotTemplate](https://github.com/TinyTakinTeller/TakinGodotTemplate/blob/a54b519f1102935ef8d09a78fb07c4c811af9860/godot/root/scripts/util/number_utils.gd) | 2024 TinyTakinTeller |
| `pathfinding` | [godot-roguelike-example](https://github.com/statico/godot-roguelike-example/blob/5fa12fd3206df9ce42284cf7aab6b41b69b7fca6/src/pathfinding.gd) | 2025 Ian Langworth |
| `skelesave` | [skelerealms](https://github.com/SlashScreen/skelerealms/blob/293dfd0b68541066bc505eadf03255d85218b4bf/scripts/misc/skelesave.gd) | 2024 Slashscreen |
| `spatial_hash_grid` | [msep.one](https://github.com/MSEP-one/msep.one/blob/bd0c184bd4e25ab4916bd65f8380a3d4894d9622/godot_project/utils/spatial_hash_grid/spatial_hash_grid.gd) | MSEP-one |
| `stack` | [GodotUIFramework](https://github.com/Liweimin0512/GodotUIFramework/blob/40aec5a09365ccfde221fc02c30e2dbf0635e271/source/data/collections/stack.gd) | 2025 GodotUIFramework Contributors |
| `status` | [PokeBrawl](https://github.com/xjoje6/PokeBrawl/blob/cd0e5f14363767663e294b36fb7c81066d4c4120/game/scripts/data/status.gd) | 2026 xjoje6 |
| `turn_order` | [godot4_turn_based_combat_system](https://github.com/LiGameAcademy/godot4_turn_based_combat_system/blob/b59a47a67dacc72df7b968f78532fa6d619082e7/scripts/core/battle/turn_order_manager.gd) | 2025 老李游戏学院 |
| `utils` | [godot-roguelike-example](https://github.com/statico/godot-roguelike-example/blob/5fa12fd3206df9ce42284cf7aab6b41b69b7fca6/src/utils.gd) | 2025 Ian Langworth |

The license of msep.one names no holder. It asks that this notice includes the
next paragraph as well as the first.

> Permission is hereby granted, free of charge, to any person obtaining a copy
> of this software and associated documentation files (the "Software"), to deal
> in the Software without restriction, including without limitation the rights
> to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
> copies of the Software, and to permit persons to whom the Software is
> furnished to do so, subject to the following conditions:
>
> The above copyright notice and this permission notice shall be included in all
> copies or substantial portions of the Software.
>
> THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
> IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
> FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
> AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
> LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
> OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
> SOFTWARE.
