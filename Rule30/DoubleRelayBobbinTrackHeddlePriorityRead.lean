import Rule30.DoubleRelayBobbinTrackHeddlePriority

/-! Verify all sixteen independent settings and the register window
at each live contact. The all-high branch enters an absorbing field. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Priority
open Packet
set_option Elab.async false
set_option maxRecDepth 80000

def code (b : Bool) := if b then 94 else 158

private def bits (a b c d : Bool) : Data := fun j =>
  match j.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

set_option maxHeartbeats 2000000 in
private theorem checked : ∀a b c d : Bool,∀j : Fin 4, Live (bits a b c d) j →
    Settle.rounds (payload (bits a b c d)) (turn j)%256=code (bits a b c d j) := by
  decide +kernel

def meeting (east : Row) (v : Data) (j : Fin 4) := run (board east v) (11*turn j)

theorem bounds (j : Fin 4) : 77≤turn j ∧ turn j≤231 := by
  exact (show ∀j : Fin 4, 77≤turn j ∧ turn j≤231 by decide) j

theorem received (east : Row) (v : Data) (j : Fin 4) (g : Live v j) :
    Has (meeting east v j) 2 8 (code (v j)) := by
  have e : bits (v 0) (v 1) (v 2) (v 3)=v := by
    funext i
    have l := i.isLt
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> rfl
  have c := checked (v 0) (v 1) (v 2) (v 3) j
  rw [e] at c
  have r := Settle.throughRounds (ready east v)
    (Settle.launched 2806 (payload v) east).2 (turn j) 8 (by have := bounds j;omega)
  intro i l
  rw [←c g,show 256=2^8 by decide,Nat.testBit_mod_two_pow,decide_eq_true l,Bool.true_and]
  exact r _ l

theorem contact (east : Row) (v : Data) (j : Fin 4) (g : Live v j) :
    let x := meeting east v j
    x 2=false ∧ x 4=true ∧ x 8=v j := by
  have r := received east v j g
  have a := r 0 (by decide)
  have b := r 2 (by decide)
  have c := r 6 (by decide)
  cases e : v j <;> rw [e] at a b c <;> exact ⟨a.symm,b.symm,c.symm⟩

private theorem packed {x : Row} {z : Nat} (p : Has x 2 34 z) :
    Center.Reverse.word x 2 34=z%2^34 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases e : i<34
  · rw [Center.word_bit _ _ e,decide_eq_true e,Bool.true_and,p i e]
  rw [decide_eq_false e,Bool.false_and]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (Center.Reverse.short ..) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem forever (east : Row) :
    Hold.Safe (run (board east (fun _ => true)) 2772) false := by
  let v : Data := fun _ => true
  have h := ready east v
  have r : Ready (run (board east v) 2772) := h.returning 252
  have p := Settle.throughRounds h (Settle.launched 2806 (payload v) east).2 252 34 (by decide)
  refine ⟨r,?_⟩
  change Center.Reverse.word (run (board east v) 2772) 0 36 ∈ Hold.field false 0
  rw [Center.Reverse.word,Center.Reverse.word.eq_2,show (0+1:Int)=1 by decide,
    show (1+1:Int)=2 by decide,r.2.2.1,r.2.2.2,show 2772=11*252 by decide,packed p]
  unfold v
  decide +kernel

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Priority
