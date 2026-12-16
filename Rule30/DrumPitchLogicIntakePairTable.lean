import Rule30.DrumPitchLogicIntakeWindow
import Rule30.DrumPitchLogicNinePanel

/-! A second independent bit crosses the first card and reaches the
front pin one quiet card later. The first computed phase survives. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Pair
open Packet
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

def mask (k : Nat) (b : Bool) := if b then 1 <<< k else 0
def stock := 0xf73cea4cd007950b998514fc80cebd84e7237a9c81f387e084e449
def seed (a c : Bool) := stock ^^^ mask 22 a ^^^ mask 61 c
def card : Radix.Card := ⟨3,true,0⟩
def start := script ++ Radix.slot card
def wake (a c : Bool) := Window.runPrefix start (seed a c)
def edge (a : Bool) : Nat := if a then 551 else 538

def route : List Nat := [
  185725,284353,447937,388892,416831,440136,371548,380718,191988,
  267850,465767,219509,363644,396023,165068,50173,356881,233312,
  183960,107484,351275,514801,464430,237906,476109,78381,189078,
  328784,407244,416778,284331,107052,405714,436793,145441,222685,
  282388,398586,325521,128696,154717,336740,225391,383696,402802,
  90650,161326,470576,182000,313395,181254,487912,106530,326278,
  384133,515641,380008,358898,251817,167311,218787,316672,294004,
  265673,339986,124773,404829,472675,465364,442707,182820,55706,
  113895,388762,375375,174693,360099,168082,109394,480355,332537,
  229800,331490,480410,110712,357536,103683,438510,473284,347904,
  458487,42231,349110,138001,350585,173554,90612,165896,419111,
  452623,444673,43654,454946,331296,323938,388518,490733,239320,
  133460,64726,321441,66870,516939,482140,432408,95826,202887,
  56122,514800,33466,267695,463819,27940,480534,58286,438146,
  144917,373195,88059,133579,153202,153202,152899,494063,153202,
  152899,494063,153202,152899,494063,153202,152899,494063,153202,
  154672,126345,153202,152899,494063,153202,152899,494063,153202,
  152899,494063,153202,154683,41298,153202,152939,448445,153202]

theorem lengths : start.length=198 ∧ route.length=162 :=
  ⟨by rw [start,List.length_append,duration.2,Radix.cost],by decide⟩

theorem firstInput : ∀a c, agree 26 (seed a c) (packet a false)=true ∧
    (seed a c).testBit 22=a ∧ (seed a c).testBit 61=c := by decide +kernel

theorem protectedStart : start.all safe=true := by
  rw [start,List.all_append,Bool.and_eq_true,script,List.all_cons,Bool.and_eq_true]
  exact ⟨safeScript,by decide +kernel⟩

/-- Split the expensive guard checks to keep peak kernel memory low. -/
def part (i : Nat) := (route.drop (18*i)).take 18

theorem safe0 : (part 0).all safe=true := by decide +kernel
theorem safe1 : (part 1).all safe=true := by decide +kernel
theorem safe2 : (part 2).all safe=true := by decide +kernel
theorem safe3 : (part 3).all safe=true := by decide +kernel
theorem safe4 : (part 4).all safe=true := by decide +kernel
theorem safe5 : (part 5).all safe=true := by decide +kernel
theorem safe6 : (part 6).all safe=true := by decide +kernel
theorem safe7 : (part 7).all safe=true := by decide +kernel
theorem safe8 : (part 8).all safe=true := by decide +kernel

theorem protectedRoute : route.all safe=true := by
  rw [show route=part 0++part 1++part 2++part 3++part 4++part 5++part 6++part 7++part 8
      by decide +kernel]
  simp only [List.all_append,safe0,safe1,safe2,safe3,safe4,safe5,safe6,safe7,safe8]
  rfl

theorem hidden : ∀a c,
    agree (edge a) (wake a c) (wake a false)=true ∧
    (wake a c).testBit (edge a)=xor (!a) c := by decide +kernel

theorem decode : ∀a c, Window.check (mk c a) 0 route (wake a c)=true := by decide +kernel

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic.Intake.Pair
