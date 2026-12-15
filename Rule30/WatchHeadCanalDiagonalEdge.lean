import Rule30.WatchHeadCanalDiagonalVisit

/-! The possible transitions of the two low bits form ten edges.
The masks test a necessary condition on each adjacent pair of ticks. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
open Ruler (frame)
open Flare.Coast
open Center.Reverse (word short)
open Watched.Control.Motion.Vault.Ray (hop)

private def pick (i : Nat) (a b c e : Bool) :=
  match i with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => e

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7000000 in
private theorem combine : ∀ z : Fin 16, ∀ a b c e f g h j : Bool,
    pick (z.val%4) a b c e=true → pick (hop z.val%4) f g h j=true →
    ((a && (f || (h || j))) || (b && (g || (h || j))) ||
      (c && (g || j)) || (e && (f || h)))=true := by decide +kernel

private theorem picked (d j z : Nat) (l : z<4)
    (h : (allowed d z).testBit j=true) :
    pick z ((allowed d 0).testBit j) ((allowed d 1).testBit j)
      ((allowed d 2).testBit j) ((allowed d 3).testBit j)=true := by
  rcases (show z=0 ∨ z=1 ∨ z=2 ∨ z=3 by omega) with rfl|rfl|rfl|rfl <;> exact h

theorem support {z i d : Nat} (l : z<4) (a : i<533) (b : d<533)
    (h : possible plate i z=true)
    (g : possible plate ((i+d)%533) (z ^^^ 1)=true) :
    (allowed d z).testBit i=true := by
  rw [allowed,Nat.testBit_and,Bool.and_eq_true]


  have v : z ^^^ 1 < 4 := Nat.xor_lt_two_pow (n:=2) l (by decide)
  refine ⟨(lookup ⟨z,l⟩ ⟨i,a⟩).trans h, spinYes a b ?_⟩
  exact (lookup ⟨_,v⟩ ⟨_,Nat.mod_lt (i+d) (by decide)⟩).trans g

set_option exponentiation.threshold 1024
private theorem small (z d : Nat) : allowed d z<2^533 := by
  apply Nat.and_lt_two_pow
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem transition {z i d : Nat} (l : z<16) (a : i<533)
    (h : (allowed d (z%4)).testBit i=true)
    (g : (allowed d (hop z%4)).testBit ((i+493)%533)=true) :
    (edges d).testBit i=true := by
  have v (x y : Nat) : (spin (x ||| y) 493).testBit i=
      ((spin x 493).testBit i || (spin y 493).testBit i) := by
    simp only [spin,Nat.testBit_mod_two_pow,decide_eq_true a,Bool.true_and,
      Nat.testBit_shiftRight,Nat.testBit_or,Nat.testBit_shiftLeft]
    cases decide (493+i≥533) <;> simp <;> ac_rfl
  simp only [edges,Nat.testBit_or,Nat.testBit_and,v,spinAt (d:=493) (small _ _) a (by decide)]
  exact combine ⟨z,l⟩ _ _ _ _ _ _ _ _ (picked d i (z%4) (by omega) h)
    (picked d _ (hop z%4) (by omega) g)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Frontier.Diagonal
