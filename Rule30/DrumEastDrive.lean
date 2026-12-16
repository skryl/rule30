import Rule30.DrumEastTable

/-! A 45-turn common release. The central command is where a
specific physical bit enters the westbound path. -/
namespace Rule30.DrumEast.Connect
open DrumMirror.Rail (Held copies check Bounds code)
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def approach : List Nat := [132211,344876,308449,482233,196690,225374,334875,272475,27321,91300,452853]
def hinge := 357030
def afterA : List Nat := [502548,175005,331733,248210,407031,113901,433845,132900,295509,137515,453255,282688,22472,185695,338421,181198]
def afterB : List Nat := [67001,342462,461650,131996,80703,26621,147104,118029,298113,423114,387209,109292,350086,284263,313547,231782,323610]
def finish := afterA ++ afterB
def route := approach ++ hinge::finish

theorem safeApproach : approach.all safe=true := by decide +kernel
theorem safeHinge : safe hinge=true := by decide +kernel
theorem safeA : afterA.all safe=true := by decide +kernel
theorem safeB : afterB.all safe=true := by decide +kernel
theorem safeFinish : finish.all safe=true := by rw [finish,List.all_append,safeA,safeB];rfl
theorem safeRoute : route.all safe=true := by
  rw [route,List.all_append,safeApproach,List.all_cons,safeHinge,safeFinish];rfl

end Rule30.DrumEast.Connect
