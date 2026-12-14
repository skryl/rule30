import Rule30.FourLow

/-!
Two steering operations at different dates of a single history.
Set the first low write at tick 1. In the delayed branch also
set the next digit after the first local subtraction at tick 108.
-/
namespace Rule30.Four
open Packet Plan.Packed
open Diamond (Digits)
open Forward (put)
open Forward.Cert (edited edit)
open Diagonal.Packets.Ground (right)
set_option exponentiation.threshold 1024
set_option maxRecDepth 12000

theorem initial_writes (u v : Bool) (p : Digits) :
    right (seed u v p) 1 24=(!u) ∧ right (seed u v p) 2 24=u := by
  have a := (head u v p).after (m:=500) 1 (by decide) 476 (by decide)
  have b := (head u v p).after (m:=500) 2 (by decide) 476 (by decide)
  exact ⟨a.symm.trans (by cases u <;> cases v <;> decide),
    b.symm.trans (by cases u <;> cases v <;> decide)⟩

theorem first_choice (u v w : Bool) (p : Digits) :
    run (seed w v p) 1=put (run (seed u v p) 1) 25 (!w) := by
  have a := (head w v p).after (m:=500) 1 (by decide)
  have b := edited ((head u v p).after (m:=500) 1 (by decide)) 476 (!w)
  have z := b.replace (Nat.le_refl _) (show agree 500
      (edit (evolve (front u v) 1) 476 (!w)) (evolve (front w v) 1)=true by
    cases u <;> cases v <;> cases w <;> decide)
  funext j
  by_cases inside : 23≤j ∧ j≤25
  · let i := (j+451).toNat
    have e := (a i (by unfold i;omega)).symm.trans (z i (by unfold i;omega))
    rw [show (-452:Int)+↑(1:Nat)+↑i=j by unfold i;omega] at e
    exact e
  rw [put,if_neg (by omega)]
  apply light_cone
  intro i l h
  rw [load_low u v w,put,if_neg (by omega)]

theorem written (u v : Bool) (p : Digits) :
    right (seed u v p) 108 24=(!u) ∧
    right (seed u v p) 108 (-125)=(v ^^ (!u)) := by
  apply two
  exact (local_cycle u v p 1 (by decide)).trans (by cases u <;> cases v <;> decide)

theorem next_choice (v w : Bool) (p : Digits) :
    run (seed true w p) 108=put (run (seed true v p) 108) (-17) w := by
  have a := (head_more true w p 548).after (m:=332) 108 (by decide)
  have b := edited ((head_more true v p 548).after (m:=332) 108 (by decide)) 327 w
  have z := b.replace (Nat.le_refl _) (show agree 332
      (edit (evolve (front true v) 108) 327 w) (evolve (front true w) 108)=true by
    cases v <;> cases w <;> decide +kernel)
  funext j
  by_cases inside : -233≤j ∧ j≤ -17
  · let i := (j+344).toNat
    have e := (a i (by unfold i;omega)).symm.trans (z i (by unfold i;omega))
    rw [show (-452:Int)+↑(108:Nat)+↑i=j by unfold i;omega] at e
    exact e
  rw [put,if_neg (by omega)]
  apply light_cone
  intro i l h
  rw [load_next true v w,put,if_neg (by omega)]

theorem both (u v w : Bool) (p : Digits) :
    put (run (put (run (seed u v p) 1) 25 false) 107) (-17) w=
      run (seed true w p) 108 := by
  rw [← show run (seed true v p) 1=put (run (seed u v p) 1) 25 false from
      first_choice u v true p,← run_add,next_choice v w]

end Rule30.Four
