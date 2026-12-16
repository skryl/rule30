import Rule30.DoubleRelayBobbinTrackClosing
import Rule30.DoubleRelayBobbinTrackTimingThirty
import Rule30.DoubleRelayBobbinTrackTimingGeneration

/-! Three real read bits ten commands apart. They require neither tape
length nor a supplied zero continuation. High positions in either
generation occupy only two consecutive residues modulo four. -/
namespace Rule30.DoubleRelay.Bobbin.Track
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {q : CTS.Program}

def High (x : CTS.Config q) (j : Nat) :=
  (iterateSource CTS.next x j).tape.head?=some true
def Triple (x : CTS.Config q) (j : Nat) := High x j ∧ High x (j+10) ∧ High x (j+20)

namespace Triple
open Weave (State Machine letter record middle input Script)

def Aligned (t : Nat) (w : Word) : Prop :=
  w.length%4=0 ∧ ∀i,w[i]?=some true → i+4<w.length ∧ (i%4=t ∨ i%4=t+1)

theorem append {t : Nat} {u v : Word} (h : Aligned t u) (g : Aligned t v) :
    Aligned t (u++v) := by
  obtain ⟨a,b⟩ := h
  obtain ⟨d,e⟩ := g
  refine ⟨by rw [List.length_append];omega,?_⟩
  intro i r
  rw [List.length_append]
  by_cases l : i<u.length
  · rw [List.getElem?_append_left l] at r
    have := b i r
    omega
  rw [List.getElem?_append_right (by omega)] at r
  have := e _ r
  omega

theorem one (b : Bool) : Aligned 0 (letter b) := by
  refine ⟨by cases b <;> rfl,?_⟩
  intro i e
  have u : ∀b (j : Fin (letter b).length), (letter b)[j.val]?=some true →
      j.val+4<(letter b).length ∧ (j.val%4=0 ∨ j.val%4=1) := by decide
  exact u b ⟨i,List.getElem?_eq_some_iff.mp e |>.choose⟩ e

theorem two (b : Option Bool) : Aligned 2 (record b) := by
  refine ⟨by cases b with | none => rfl | some b => cases b <;> rfl,?_⟩
  intro i e
  have u : ∀b (j : Fin (record b).length), (record b)[j.val]?=some true →
      j.val+4<(record b).length ∧ (j.val%4=2 ∨ j.val%4=3) := by
    intro a
    cases a with
    | none => decide
    | some a => cases a <;> decide
  exact u b ⟨i,List.getElem?_eq_some_iff.mp e |>.choose⟩ e

theorem first (w : Word) : Aligned 0 (input w) := by
  induction w with
  | nil => simp [Aligned,input]
  | cons b w ih => exact append (one b) ih

theorem second (s : Script) : Aligned 2 (middle s) := by
  induction s with
  | nil => simp [Aligned,middle]
  | cons b s ih => exact append (two b) ih

theorem cross {x : CTS.Config q} {i t : Nat} (a : Aligned t x.tape)
    (h : High x i) (k : High x (i+10)) (d : i<x.tape.length) :
    i+4<x.tape.length ∧ x.tape.length≤i+10 := by
  have e := a.2 i ((Timing.cut x i d).2.symm.trans h)
  refine ⟨e.1,?_⟩
  apply Nat.le_of_not_gt
  intro l
  have g := a.2 _ ((Timing.cut x (i+10) (by omega)).2.symm.trans k)
  omega

theorem split {x y : CTS.Config q} {n m i : Nat}
    (a : Aligned n x.tape) (b : Aligned m y.tape)
    (e : iterateSource CTS.next x x.tape.length=y) (s : 16≤y.tape.length)
    (d : i<x.tape.length) (r : Triple x i) : False := by
  obtain ⟨f,g⟩ := cross a r.1 r.2.1 d
  let j := i+10-x.tape.length
  have j1 : High y j := by
    have h := r.2.1
    rw [High,show i+10=x.tape.length+j by unfold j;omega,Code.plus,e] at h
    exact h
  have j2 : High y (j+10) := by
    have h := r.2.2
    rw [High,show i+20=x.tape.length+(j+10) by unfold j;omega,Code.plus,e] at h
    exact h
  have u := cross b j1 j2 (by unfold j;omega)
  unfold j at u
  omega

theorem later {x y : CTS.Config q} {i k : Nat} (e : iterateSource CTS.next x k=y)
    (d : k≤i) (r : Triple x i) : Triple y (i-k) := by
  subst y
  unfold Triple High
  rw [←Code.plus,←Code.plus,←Code.plus,show k+(i-k)=i by omega,
    show k+(i-k+10)=i+10 by omega,show k+(i-k+20)=i+20 by omega]
  exact r

end Triple
end Rule30.DoubleRelay.Bobbin.Track
