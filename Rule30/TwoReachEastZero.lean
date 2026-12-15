import Rule30.TwoReachEastHidden

/-!
The noncyclic blank extension of the initial word provides a
one-site zero test of the whole natural number. Every positive
magnitude has a filled extension forced by its previous cycle.
-/
namespace Rule30.Two.Reach.East
open Packet Plan.Packed Stride
open Recurrent (frame translate)
namespace Dial

private def plan (q : Phase) (high : Bool) := Stride.parse ([
  "133333333333333333333133333333333333333313333333333313333133133333333333",
  "33333333333333333333333333333333333333333333333333333333333333333333",
  "1313333133333333313333333133333133133333333333333133113333333333333333133313",
  "33331133333133333333333333133333333333333311333313333313313333333333333333",
  "13333333333333333333313333333333333333331333333333331333333333333333",
  "333333333333333333333333333333333333333333133333333333333333333333",
  "131333313333333331333333313333313313333333333333313311333333333333333333",
  "333311333331333333333333331333333333333333113333133333133133333333313333"
  ][4*high.toNat+q.val]!)

private def time (b : Bool) := if b then 196 else 204
private def index (b : Bool) := if b then 546 else 527

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem valid (q : Phase) (b : Bool) :
    elapsed (plan q b)=time b ∧
    checkSteps (evolve (premise q) (time b)) (index b+1)
      822 (premise q) (plan q b)=true ∧
    (evolve (premise q) (time b)).testBit (index b)=b := by
  decide +revert

private theorem marker {x : Row} {q : Phase} (h : Ready x q) (b : Bool) :
    run x (time b) (-285+↑(time b)+↑(index b))=b := by
  have g := Stride.sound h.input (valid q b).2.1
  rw [(valid q b).1] at g
  exact (g _ (Nat.lt_succ_self _)).symm.trans (valid q b).2.2

theorem Ready.positive {x : Row} {q : Phase} (h : Ready x q) :
    run (frame x 15) 1 547=true ∧ run (frame x 15) 9 536=false := by
  unfold frame
  rw [translate,translate,← run_add,← run_add]
  exact ⟨marker h true,marker h false⟩

end Dial

private theorem empty : run seed 1 547=false ∧ run seed 9 536=true := by
  have u : Has seed 527 19 0x159 := by
    exact fun i e =>
      (show ∀ j : Fin 19, (0x159:Nat).testBit j.val=seed (527+j.val)
        by decide +kernel) ⟨i,e⟩
  have z : Has seed 546 3 0 := by
    exact fun i e =>
      (show ∀ j : Fin 3, (0:Nat).testBit j.val=seed (546+j.val)
        by decide +kernel) ⟨i,e⟩
  exact ⟨(z.after (m:=1) 1 (by decide) 0 (by decide)).symm,
    (u.after (m:=1) 9 (by decide) 0 (by decide)).symm.trans (by decide +kernel)⟩

theorem positive (n : Nat) : run (counter n) 1 547=decide (n≠0) := by
  cases n with
  | zero => rw [counter,Nat.mul_zero,Recurrent.frame_zero,empty.1];rfl
  | succ n =>
    rw [← advance n 1]
    rw [(ready n).positive.1];rfl

theorem zero (n : Nat) : run (counter n) 9 536=decide (n=0) := by
  cases n with
  | zero => rw [counter,Nat.mul_zero,Recurrent.frame_zero,empty.2];rfl
  | succ n =>
    rw [← advance n 1]
    rw [(ready n).positive.2];rfl

theorem zero_at (n k : Nat) :
    run ((encoding n).row []) (195*k+9) (536-90*(k:Int))=decide (n+k=0) := by
  have v := zero (n+k)
  rw [← advance] at v
  unfold frame at v
  rw [translate,← run_add,show 13*(15*k)=195*k by omega,
    show 6*↑(15*k:Nat)=90*(k:Int) by omega] at v
  rw [encoded]
  exact v

end Rule30.Two.Reach.East
