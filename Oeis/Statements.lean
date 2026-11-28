import Oeis.A40
import Oeis.A5132
import Oeis.A38098
import Oeis.A67599
import Oeis.A72200
import Oeis.A86766
import Oeis.A101779
import Oeis.A108569
import Oeis.A110835
import Oeis.A114216
import Oeis.A120424
import Oeis.A167918
import Oeis.A190969
import Oeis.A214560
import Oeis.A219838
import Oeis.A230241
import Oeis.A233549
import Oeis.A237578
import Oeis.A245212
import Oeis.A262781

/-!
# One named statement per problem

Each is the type of a theorem that Formal Conjectures states and tags as open, taken by name.
Nothing in this goal handles the text of a statement. Written by tools/import_oeis.py.
-/

/-- OEIS A000040: `OeisA40.conjecture` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a40_conjecture.Statement : Prop := type_of% @OeisA40.conjecture

/-- OEIS A005132: `OeisA5132.conjecture` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a5132_conjecture.Statement : Prop := type_of% @OeisA5132.conjecture

/-- OEIS A038098: `OeisA38098.conjecture1` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a38098_conjecture1.Statement : Prop := type_of% @OeisA38098.conjecture1

/-- OEIS A038098: `OeisA38098.conjecture2` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a38098_conjecture2.Statement : Prop := type_of% @OeisA38098.conjecture2

/-- OEIS A067599: `OeisA67599.conjecture` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a67599_conjecture.Statement : Prop := type_of% @OeisA67599.conjecture

/-- OEIS A072200: `OeisA72200.conjecture` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a72200_conjecture.Statement : Prop := type_of% @OeisA72200.conjecture

/-- OEIS A086766: `OeisA86766.conjecture1` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a86766_conjecture1.Statement : Prop := type_of% @OeisA86766.conjecture1

/-- OEIS A086766: `OeisA86766.conjecture2` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a86766_conjecture2.Statement : Prop := type_of% @OeisA86766.conjecture2

/-- OEIS A086766: `OeisA86766.conjecture3` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a86766_conjecture3.Statement : Prop := type_of% @OeisA86766.conjecture3

/-- OEIS A101779: `OeisA101779.conjecture` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a101779_conjecture.Statement : Prop := type_of% @OeisA101779.conjecture

/-- OEIS A108569: `OeisA108569.conjecture` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a108569_conjecture.Statement : Prop := type_of% @OeisA108569.conjecture

/-- OEIS A110835: `OeisA110835.conjecture` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a110835_conjecture.Statement : Prop := type_of% @OeisA110835.conjecture

/-- OEIS A114216: `OeisA114216.conjecture` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a114216_conjecture.Statement : Prop := type_of% @OeisA114216.conjecture

/-- OEIS A120424: `OeisA120424.conjecture1` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a120424_conjecture1.Statement : Prop := type_of% @OeisA120424.conjecture1

/-- OEIS A120424: `OeisA120424.conjecture2` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a120424_conjecture2.Statement : Prop := type_of% @OeisA120424.conjecture2

/-- OEIS A167918: `OeisA167918.conjecture_infinite` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a167918_conjecture_infinite.Statement : Prop := type_of% @OeisA167918.conjecture_infinite

/-- OEIS A167918: `OeisA167918.conjecture1` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a167918_conjecture1.Statement : Prop := type_of% @OeisA167918.conjecture1

/-- OEIS A167918: `OeisA167918.conjecture2` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a167918_conjecture2.Statement : Prop := type_of% @OeisA167918.conjecture2

/-- OEIS A190969: `OeisA190969.conjecture_1` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a190969_conjecture_1.Statement : Prop := type_of% @OeisA190969.conjecture_1

/-- OEIS A190969: `OeisA190969.conjecture_2` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a190969_conjecture_2.Statement : Prop := type_of% @OeisA190969.conjecture_2

/-- OEIS A214560: `OeisA214560.conjecture` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a214560_conjecture.Statement : Prop := type_of% @OeisA214560.conjecture

/-- OEIS A219838: `OeisA219838.conjecture_1` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a219838_conjecture_1.Statement : Prop := type_of% @OeisA219838.conjecture_1

/-- OEIS A219838: `OeisA219838.conjecture_2` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a219838_conjecture_2.Statement : Prop := type_of% @OeisA219838.conjecture_2

/-- OEIS A219838: `OeisA219838.conjecture_3` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a219838_conjecture_3.Statement : Prop := type_of% @OeisA219838.conjecture_3

/-- OEIS A230241: `OeisA230241.conjecture` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a230241_conjecture.Statement : Prop := type_of% @OeisA230241.conjecture

/-- OEIS A233549: `OeisA233549.conjecture_1` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a233549_conjecture_1.Statement : Prop := type_of% @OeisA233549.conjecture_1

/-- OEIS A233549: `OeisA233549.conjecture_2` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a233549_conjecture_2.Statement : Prop := type_of% @OeisA233549.conjecture_2

/-- OEIS A233549: `OeisA233549.conjecture_3` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a233549_conjecture_3.Statement : Prop := type_of% @OeisA233549.conjecture_3

/-- OEIS A237578: `OeisA237578.conjecture_1` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a237578_conjecture_1.Statement : Prop := type_of% @OeisA237578.conjecture_1

/-- OEIS A237578: `OeisA237578.conjecture_2` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a237578_conjecture_2.Statement : Prop := type_of% @OeisA237578.conjecture_2

/-- OEIS A237578: `OeisA237578.conjecture_3` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a237578_conjecture_3.Statement : Prop := type_of% @OeisA237578.conjecture_3

/-- OEIS A245212: `OeisA245212.conjecture` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a245212_conjecture.Statement : Prop := type_of% @OeisA245212.conjecture

/-- OEIS A262781: `OeisA262781.conjecture_1` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a262781_conjecture_1.Statement : Prop := type_of% @OeisA262781.conjecture_1

/-- OEIS A262781: `OeisA262781.conjecture_2` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a262781_conjecture_2.Statement : Prop := type_of% @OeisA262781.conjecture_2

/-- OEIS A262781: `OeisA262781.conjecture_3` in Formal Conjectures, tagged open there on 2026-11-27. -/
abbrev OeisGoal.a262781_conjecture_3.Statement : Prop := type_of% @OeisA262781.conjecture_3
