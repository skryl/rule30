import Rule30.WatchHeadRomWrite

/-!
The logical bit of every surviving symbol has the same address
before the pop and after the append. The old final symbol changes
its lookahead on an extension. Both of its lowest two bits survive
that change, and the whole corresponding physical band returns.
-/
namespace Rule30.HeadRom
open Rotor.Front.Pair.Compass.Pulse (Word)
open HeadPilot (q)

theorem lowBits (b : Bool) (h : Option Bool) : digit b h%4=if b then 0 else 2 := by
  cases h with
  | none => cases b <;> decide
  | some u => cases b <;> cases u <;> decide

theorem payload {b : Bool} {i : Nat} {w : Word} (e : w[i]?=some b)
    (c : Nat) (h : c≤1) : (body w+c).testBit (5*i+1)=(!b) := by
  induction w generalizing i c with
  | nil => simp at e
  | cons a w ih =>
    cases i with
    | zero =>
      simp at e
      subst a
      have z := lowBits b w.head?
      rw [body,Nat.mul_zero,Nat.testBit_add_one,Nat.testBit_zero]
      cases b
      · exact decide_eq_true (by simp only [Bool.false_eq_true,if_false] at z;omega)
      exact decide_eq_false (by rw [if_pos rfl] at z;omega)
    | succ i =>
      have l := digits a w.head?
      rw [body,show digit a w.head?+32*body w+c=2^5*body w+(digit a w.head?+c) by omega,
        Nat.testBit_two_pow_mul_add _ (show digit a w.head?+c<2^5 by omega),
        if_neg (by omega),show 5*(i+1)+1-5=5*i+1 by omega]
      rw [List.getElem?_cons_succ] at e
      exact ih e 0 (by decide)

theorem symbol (j : Nat) {b : Bool} {i : Nat} {w : Word} (e : w[i]?=some b) :
    (launch j w).testBit (5*(j+i)+1)=(!b) := by
  rw [launch,scale,Nat.testBit_two_pow_mul,decide_eq_true (by omega),Bool.true_and,
    show 5*(j+i)+1-5*j=5*i+1 by omega]
  exact payload e 1 (by decide)

theorem survives (j : Nat) (a : Bool) (v : Word) {b : Bool} {i : Nat} {w : Word}
    (e : w[i]?=some b) :
    let k := 5*(j+1+i)+1
    (launch j (a::w)).testBit k=(!b) ∧ (launch (j+1) (w++v)).testBit k=(!b) := by
  have p : i<w.length := by
    by_cases h : i<w.length
    · exact h
    rw [List.getElem?_eq_none (by omega)] at e
    contradiction
  dsimp only
  constructor
  · rw [show j+1+i=j+(i+1) by omega]
    exact symbol j (by rw [List.getElem?_cons_succ,e])
  exact symbol (j+1) (by rw [List.getElem?_append_left p,e])

theorem multiple (v : Word) : 4 ∣ number v 2 := by
  have z := lowBits false v.head?
  rw [if_neg (by decide)] at z
  rw [number,body]
  omega

theorem saved (d : Deck) (j : Nat) {w : Word} (v : Word) (a : w≠[]) :
    q.matchesAt (row d j (w++v)) (row d j w) (5*slot j w+2)=true := by
  rw [row,row,same,←appended,q.period,Nat.pow_add,duration,count,if_neg a]
  exact Nat.mul_dvd_mul_left _ (multiple v)

theorem unchanged (d : Deck) (j : Nat) {w : Word} (v : Word) (i : Nat) (h : i<w.length) :
    let u := q.tap (5*(j+i)+1)
    row d j (w++v) u=row d j w u := by
  have e : w≠[] := by intro z;rw [z,List.length_nil] at h;omega
  have a := q.geometry (5*(j+i)+1)
  have g := saved d j v e
  exact (q.band ..).mp g _ (q.decreasing (by unfold slot;omega)) (by omega)

end Rule30.HeadRom
