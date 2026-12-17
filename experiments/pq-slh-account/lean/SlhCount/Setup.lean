import Blanc.Lift.BrainChain.SlhLift.Check
import Blanc.Lift.BrainChain.SlhCount.Walk

/-!
# The verifier's certificate, set up for counting

`prog` is the lifted program of the verifier's runtime (`SlhLift/Cert.lean`, checked against the
19,911 bytes by `cert_check`).  `table` bounds the `.exec` steps of every entry whose bound needs
no value: 0 for every entry with no `CALL`-family instruction in reach, 1 for `_f` (one SHA-256
call), 3 for `_forsTriple` (three `_f` calls).  `noHalt` lists the entries that cannot halt the
frame (their only terminal instruction is `REVERT`).  Both are kernel checks.
-/

namespace Blanc.Lift.BrainChain.SlhCount

open Jaune Blanc Blanc.Lift Blanc.Lift.BrainChain.SlhLift

/-- The verifier's lifted program. -/
abbrev prog : List SFunc := cert.prog

/-- Static bounds on `.exec` steps, by entry. -/
def table : List (Nat × Nat) :=
  [(1, 0), (3, 0), (5, 0), (6, 0), (7, 0), (10, 0), (11, 0), (12, 0), (13, 0), (14, 0), (15, 0), (16, 0),
   (17, 0), (18, 0), (20, 0), (21, 0), (22, 0), (24, 0), (26, 0), (27, 0), (28, 0), (29, 0), (30, 0), (31, 0),
   (32, 0), (33, 0), (34, 0), (35, 0), (37, 0), (38, 0), (39, 0), (40, 0), (41, 0), (42, 0), (43, 0), (44, 0),
   (45, 0), (46, 0), (47, 0), (48, 0), (49, 0), (50, 0), (51, 0), (53, 0), (56, 0), (57, 0), (58, 0), (59, 0),
   (62, 0), (63, 0), (64, 0), (65, 0), (66, 0), (67, 0), (68, 0), (69, 0), (70, 0), (71, 0), (75, 0), (77, 0),
   (78, 0), (79, 0), (80, 0), (81, 0), (82, 0), (83, 0), (85, 0), (86, 0), (87, 0), (88, 0), (89, 0), (90, 0),
   (95, 0), (96, 0), (97, 0), (100, 0), (103, 0), (104, 0), (105, 0), (76, 1), (60, 1), (61, 1), (36, 3), (8, 3),
   (9, 3), (54, 3)]

theorem table_ok : BoundTable prog table = true := by decide +kernel

/-- Entries that never halt the frame. -/
def noHalt : List Nat :=
  [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 24, 25,
   26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
   46, 47, 48, 49, 50, 51, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66,
   67, 68, 69, 70, 71, 72, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 85, 86, 87, 88,
   89, 91, 93, 94, 95, 96, 97, 98, 99, 100, 101]

theorem noHalt_ok : NoHaltSet prog noHalt = true := by decide +kernel

end Blanc.Lift.BrainChain.SlhCount
