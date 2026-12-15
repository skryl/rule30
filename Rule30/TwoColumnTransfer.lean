import Rule30.TwoColumnBlindClosed

/-!
An increment with a running successor is usable. When there is at
most one such X increment, two successive final level crossings
use that same label. At least one must have positive Y. This gives
a short rising segment whose exits are forced by the table.
-/
namespace Rule30.Two.Column.Path.Transfer
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {h b i t : Nat} {q r : Label m}

def single (p : Table m) :=
  ∀ q j r k, p q=.incX j → p j≠.halt → p r=.incX k → p k≠.halt → q=r

def pair (p : Table m) := single p ∧ single (swapped p)

theorem bound (p : Table m) (s : State m) (i j : Nat) (e : i≤j) :
    (stateAt p s j).x+i≤(stateAt p s i).x+j := by
  induction j with
  | zero => simp [show i=0 by omega]
  | succ j ih =>
    by_cases l : i=j+1
    · simp [l]
    have v := ih (by omega)
    rw [Height.last]
    generalize stateAt p s j=c at *
    cases g : p c.pc <;> simp [step,g] <;> (try split <;> simp) <;> omega

structure Rise (p : Table m) (s : State m) : Prop where
  high : 0<s.x
  first : ∃ h, First.atStep p s h ∧ 4<h
  higher : ∀ j, 0<j → j≤4 → s.x<(stateAt p s j).x

theorem witness (a : First.atStep p s h) (l : t≤h) (v : s.x≤b)
    (e : b+5≤(stateAt p s t).x) :
    ∃ i, i+5≤t ∧ (stateAt p s i).x=b ∧
      (∀ j, i<j → j≤t → b<(stateAt p s j).x) ∧
      (0<b → Rise p (stateAt p s i)) := by
  obtain ⟨i,r,u,w⟩ := Height.cross p s t b v (by omega)
  have := bound p s _ _ r
  refine ⟨i,by omega,u,w,fun f => ⟨by omega,⟨h-i,Height.drop a (by omega),by omega⟩,?_⟩⟩
  intro j k d
  rw [← Height.add,u]
  exact w _ (by omega) (by omega)

theorem Rise.running (a : Rise p s) (i : Nat) (e : i≤4) : p (stateAt p s i).pc≠.halt := by
  obtain ⟨_,g,d⟩ := a.first
  exact g.2 i (by omega)

theorem Rise.inc (a : Rise p s) : ∃ q, p s.pc=.incX q ∧ p q≠.halt := by
  have e : s.x<(step p s).x := a.higher 1 (by omega) (by omega)
  cases g : p s.pc with
  | incX q =>
    have v : p (step p s).pc≠.halt := a.running 1 (by omega)
    exact ⟨q,rfl,by simpa [step,g] using v⟩
  | _ => simp [step,g] at e <;> split at e <;> simp at e <;> omega

theorem rise (a : First.atStep p s h) (u : single p) (l : t≤h)
    (e : s.x+7≤(stateAt p s t).x) : ∃ c, Rise p c ∧ 0<c.y := by
  obtain ⟨i,r,x,f,g⟩ := witness a l (b:=s.x+1) (by omega) (by omega)
  obtain ⟨j,d,y,f2,w⟩ := witness a l (b:=s.x+2) (by omega) (by omega)
  specialize g (by omega)
  specialize w (by omega)
  by_cases v : 0<(stateAt p s i).y
  · exact ⟨_,g,v⟩
  refine ⟨_,w,?_⟩
  apply Nat.pos_of_ne_zero
  intro z
  obtain ⟨_,c,o⟩ := g.inc
  obtain ⟨_,k,n⟩ := w.inc
  have r0 : i<j := by
    by_cases e0 : i<j
    · exact e0
    by_cases eq : i=j
    · rw [eq] at x;omega
    have := f2 i (by omega) (by omega)
    omega
  have t0 := Height.falls a r0 (by omega) (u _ _ _ _ c o k n) (by omega) (by
    intro m r1 r2
    by_cases a0 : m=i
    · rw [a0,x];omega
    have := f m (by omega) (by omega)
    omega)
  omega

end Rule30.Two.Column.Path.Transfer
