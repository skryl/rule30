import Rule30.QuickLibrarySteerPicketWaveBoard

namespace Rule30.Quick.Seven.Library.Steer.Picket.Wave
open Vault Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000

/-! Site 93 computes NOR on tick four. The first low travels
through all thirteen gaps for input 10 alone. -/

def start (j : Nat) :=
  ([164,153,142,129,116,103,90,77,64,51,38,25,12,1] : List Nat)[j]?.getD 0

private def pulseTest (j : Nat) :=
  let p := 658+7*j
  let n := start j
  decide (4*n+2≤p ∧ p+4*n+45≤1360) && trace false n p (data true false)

private theorem pulses : ∀j : Fin 14,pulseTest j.val=true := by decide +kernel

private def stop (a b : Bool) : Nat × Nat :=
  if a then (9,31) else if b then (10,13) else (11,13)

private def closedTest (a b : Bool) :=
  let j := (stop a b).1
  let n := (stop a b).2
  let p := 658+7*j
  decide (j≤13 ∧ 4*n+2≤p ∧ p+4*n+45≤1360) && trace true n p (data a b)

private theorem stops : ∀a b : Bool,(a && !b)=false → closedTest a b=true :=
  by decide +kernel

variable {x : Row} {a b : Bool} {j : Nat}

theorem Board.source (h : Board x a b) : run x 4 93= !(a || b) := by
  have d := h.packed.after (m:=1352) 4 (by decide)
  have u := d 745 (by decide)
  exact u.symm.trans (by cases a <;> cases b <;> decide +kernel)

theorem arrive (h : Board x true false) (l : j≤13) :
    trip (atStation x j) (start j) := by
  have a := pulses ⟨j,by omega⟩
  simp only [pulseTest,Bool.and_eq_true,decide_eq_true_eq] at a
  exact traced (placed (h.initial l)) (shifted h.packed (by omega)) a.1.1 a.1.2 a.2

theorem rejected (h : Board x a b) (q : (a && !b)=false) : silent x := by
  have a := stops a b q
  simp only [closedTest,Bool.and_eq_true,decide_eq_true_eq] at a
  have p := h.initial a.1.1
  exact protect p (traced (placed p) (shifted h.packed (by omega)) a.1.2.1 a.1.2.2 a.2)

theorem accepted (h : Board x true false) :
    alarm x 656 ∧ ∀t<656,¬alarm x t := by
  have g : trip x 164 := by
    have e := arrive h (j:=0) (by decide)
    have p : atStation x 0=x := by funext i;simp [atStation]
    rw [p,show start 0=164 by decide] at e
    exact e
  rw [show 656=4*164 by decide]
  exact Head.first (x:=x) (n:=164) (fun i l => h.pre i (by omega)) g

theorem clear (h : Board x a b) (q : (a && !b)=false) (t : Nat) : ¬alarm x t :=
  Head.beforeTrip (n:=t+1) (fun i l => h.pre i (by omega))
    (fun i _ => rejected h q i) _ (by omega)

end Rule30.Quick.Seven.Library.Steer.Picket.Wave
