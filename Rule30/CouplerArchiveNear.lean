import Rule30.CouplerArchiveVoice

/-! Rule out all mistaken alignments near an actual arrival. -/
namespace Rule30.Coupler.Archive.Pickup
open Center.Reverse (word short)
open MovingReel.March
open ForwardLoom.Braid (view view_run)
set_option maxRecDepth 16000
set_option maxHeartbeats 800000
set_option Elab.async false

variable {x : Row} {i j : Int} {m n k r s t u v w : Nat} {a b c : Bool}

def lower : Nat := 0x43b09fae26709c2e439e61da1
def lead : Nat := 0xea

theorem older (e : Drive.West x Triple.loop) : word x (-104) 104=lower := by
  have d : Echo.Agree (Drive.field Triple.loop)
      (Echo.route (Triple.passes 8) (fun _=>false)) 104 := by
    rw [Triple.fixed 8]
    exact Echo.through (k:=0) (fun i l m=>by omega) _
  rw [Center.words_equal (y:=Echo.route (Triple.passes 8) (fun _=>false)) (b:=-104)
    (fun i l => (e _ (by omega)).trans (d _ (by omega) (by omega)))]
  decide +kernel

theorem header (e : Trace x i (pulse a b c)) (l : t<9) :
    run x t i=lead.testBit t := by
  have g : pulse a b c%2^9=lead := by
    cases a <;> cases b <;> cases c <;> decide +kernel
  rw [←g,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and,e _ (by omega)]

def off (d h : Nat) :=
  decide (26*d≤h+60) || (List.range 9).any (fun t=>
    sample 104 lower (h+t) (108-13*d) == some (!lead.testBit t))

set_option maxHeartbeats 5500000 in
theorem offChecked : (List.range 6).all (fun d=>(List.range 26).all (off d))=true :=
  by decide +kernel

theorem near (e : Drive.West x Triple.loop) (l : k≤5) (f : t<26)
    (d : t+60<26*k) (z : Trace (run x t) (4-13*↑k) (pulse a b c)) : False := by
  have g := List.all_eq_true.mp offChecked k (List.mem_range.mpr (by omega))
  have y := List.all_eq_true.mp g t (List.mem_range.mpr f)
  rw [off,decide_eq_false (by omega : ¬26*k≤t+60),Bool.false_or,List.any_eq_true] at y
  obtain ⟨u,m,p⟩ := y
  have r := point (older e) (eq_of_beq p)
  have q := header z (List.mem_range.mp m)
  rw [←run_add] at q
  rw [show (-104:Int)+↑(108-13*k:Nat)=4-13*↑k by omega,q] at r
  exact (Bool.not_eq_self _).mp r.symm

def noOverlap (a b c : Bool) :=
  (List.range 60).all (fun d=>(List.range 9).any (fun t=>
    (pulse a b c).testBit (d+1+t) != lead.testBit t))

theorem suffixes (a b c : Bool) : noOverlap a b c=true := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem overlap {d e f : Bool} (g : Trace x i (pulse a b c)) (l : 0<k) (m : k≤60)
    (h : Trace (run x k) i (pulse d e f)) : False := by
  have q := List.all_eq_true.mp (suffixes a b c) (k-1) (List.mem_range.mpr (by omega))
  obtain ⟨u,b,r⟩ := List.any_eq_true.mp q
  have z := header h (List.mem_range.mp b)
  rw [←run_add,g _ (by have := List.mem_range.mp b;omega)] at z
  rw [show k-1+1=k by omega,z] at r
  simp at r

end Rule30.Coupler.Archive.Pickup
