import Rule30.DrumEastDrive

/-! A second east pickup. Its 129 turns follow the first complete
register. All three input cases use exactly the same commands. -/
namespace Rule30.DrumEast.Dual
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

def group0 : List Nat := [408999,457374,109440,228407,349699,325375,28444,468742,435333,116655,79113,74585,449560,218396,427035,318129]
theorem safe0 : group0.all safe=true := by decide +kernel

def group1 : List Nat := [64523,117456,101947,365708,354119,272556,238881,233399,27956,181262,350391,313983,336470,365859,455167,245428]
theorem safe1 : group1.all safe=true := by decide +kernel

def group2 : List Nat := [173553,469114,323125,324367,196146,394025,374945,133775,268160,123578,236814,338287,446381,291628,419124,383431]
theorem safe2 : group2.all safe=true := by decide +kernel

def group3 : List Nat := [327484,295804,54629,288549,188686,469665,278780,429889,251318,144706,341760,389219,380199,218979,355588,372487]
theorem safe3 : group3.all safe=true := by decide +kernel

def group4 : List Nat := [269749,125592,137562,107799,367191,376372,331108,464332,36463,364431,55160,319223,333904,173536,63119,272185]
theorem safe4 : group4.all safe=true := by decide +kernel

def group5 : List Nat := [117704,515770,162455,456075,21940,345208,27347,144023,309636,424157,446264,58920,63570,100577,161316,377108]
theorem safe5 : group5.all safe=true := by decide +kernel

def group6 : List Nat := [298480,236833,365345,340683,271867,384432,6255,233346,171361,272432,364796,290187,369179,369942,349870,418920]
theorem safe6 : group6.all safe=true := by decide +kernel

def group7 : List Nat := [126318,489137,203344,185725,162466,382849,384328,108296,424908,54551,329840,267624,88742,382326,210383,193907,323610]
theorem safe7 : group7.all safe=true := by decide +kernel

def second := group0 ++ group1 ++ group2 ++ group3 ++ group4 ++ group5 ++ group6 ++ group7

theorem protectedSecond : second.all safe=true := by
  simp only [second,List.all_append,safe0,safe1,safe2,safe3,safe4,safe5,safe6,safe7];rfl

end Rule30.DrumEast.Dual
