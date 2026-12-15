import Rule30.ForwardLoomScaleMark

/-! No occurrence of the last 24 cells anywhere in an idle run.
This includes all joints and every common phase. -/
namespace Rule30.ForwardLoom.Scale
open HiddenTile Weave
open Weave.Block

theorem wide (b : Block) : 23≤span b := by cases b <;> decide

theorem small (b c : Block) (p : Nat) :
    field c (p+skew b) >>> (span c-23)<2^23 := by
  have z := (field_step c (p+skew b)).1
  rw [Nat.shiftRight_eq_div_pow,Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<2)),
    ←Nat.pow_add,show 23+(span c-23)=span c by have := wide c;omega]
  exact z

def neighbor : List Block → Block
  | [] => weigh
  | c::_ => c

theorem left_of {x : Row} {a : Int} {bs : List Block} {p : Nat}
    (h : Cold x a p bs) {k : Nat} (g : k<23) (l : a-↑(width bs)≤a-23+↑k) :
    x (a-23+↑k)=(field (neighbor bs) p).testBit (span (neighbor bs)-23+k) := by
  cases bs with
  | nil => rw [width] at l;omega
  | cons c bs =>
    rw [Cold] at h
    have := wide c
    rw [neighbor,show a-23+↑k=a-↑(span c)+↑(span c-23+k) by omega,h.1 _ (by omega)]

theorem inside {x : Row} {j : Int} {p : Nat} {bs : List Block} {b : Block}
    (h : Cold x j p (b::bs)) {q : Int} (e : j-↑(span b)≤q)
    (u : q<j) (a : j-↑(width (b::bs))≤q-23) : ¬Strip x (q-23) 24 key := by
  intro y
  rw [Cold] at h
  rw [width] at a
  let i := (q-(j-↑(span b))).toNat
  have l : i<span b := by unfold i;omega
  have c (k : Nat) : q-23+↑k=j-↑(span b)-23+↑(k+i) := by unfold i;omega
  apply excludes b (neighbor bs) p l
  intro k hk
  rw [←y k hk,c,link,Nat.testBit_two_pow_mul_add _ (small b (neighbor bs) p)]
  split
  · rename_i w
    rw [Nat.testBit_shiftRight,left_of h.2 w (by rw [←c];omega)]
  rename_i w
  rw [show j-↑(span b)-23+↑(k+i)=j-↑(span b)+↑(k+i-23) by omega,h.1 _ (by omega)]

theorem noKey {x : Row} {j : Int} {p : Nat} {bs : List Block}
    (h : Cold x j p bs) {q : Int} (u : q<j) (a : j-↑(width bs)≤q-23) :
    ¬Strip x (q-23) 24 key := by
  induction bs generalizing j p with
  | nil => rw [width] at a;omega
  | cons b bs ih =>
    by_cases e : j-↑(span b)≤q
    · exact inside h e u a
    rw [Cold] at h
    rw [width] at a
    exact ih h.2 (by omega) (by omega)

end Rule30.ForwardLoom.Scale
