import Rule30.QueueDialSquare
import Rule30.DoubleTapeRepeat

/-! Exact ordinary-time reach of a right-moving mask. At a selected
time T, the entire future strictly above one tap is a copy of a
prior future. On a power-of-two clock, adding just that tap suffices
to make T the first match on a finite board. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Reach
open Fast (Clock)
open Ruler (frame)
open DoubleTape (Returns)

abbrev Movie := Nat → Row
def movie (c : Clock) (t : Nat) : Movie := fun u => frame c.x (t+u)
def above (a : Int) (F : Movie → Prop) :=
  ∀x y : Movie,(∀u i,a<i → x u i=y u i) → (F x ↔ F y)
def first (c : Clock) (F : Movie → Prop) (t : Nat) :=
  F (movie c t) ∧ ∀u<t,¬F (movie c u)
def slot (c : Clock) (j : Nat) := c.P*2^j

variable (c : Clock) (j : Nat)

theorem shifted (t : Nat) :
    Rightmost (frame c.x (slot c j+t)) (frame c.x t) (c.tap j) := by
  rw [Ruler.add]
  exact Ruler.front (c.change j) t

theorem earlier {t : Nat} (l : slot c j≤t) :
    ∃s<t, ∀u i,c.tap j<i → movie c t u i=movie c s u i := by
  have p : 0<slot c j := Nat.mul_pos c.positive (Nat.two_pow_pos _)
  refine ⟨t-slot c j,by omega,?_⟩
  intro u i h
  rw [movie,movie,show t+u=slot c j+(t-slot c j+u) by omega]
  exact (shifted _ _ _).2 _ h

theorem needed {t : Nat} {F : Movie → Prop}
    (l : slot c j≤t) (g : first c F t) : ¬above (c.tap j) F := by
  intro h
  obtain ⟨s,u,e⟩ := earlier _ _ l
  exact g.2 _ u ((h _ _ e).mp g.1)

theorem depth (w : Nat) {t : Nat} {F : Movie → Prop}
    (l : slot c w≤t) (g : first c F t) : ¬above (c.d-↑w-1) F := by
  have p : 0<slot c w := Nat.mul_pos c.positive (Nat.two_pow_pos _)
  have z : Returns c.x c.d c.P := c.H
  intro h
  apply g.2 (t-slot c w) (by omega)
  apply (h (movie c t) _ _).mp g.1
  intro u i a
  have e := (z.deep w).repeatAt 1 (t-slot c w+u) i (by omega)
  rwa [Nat.mul_one,show c.P*2^w=slot c w from rfl,
    show slot c w+(t-slot c w+u)=t+u by omega] at e

def same (x : Row) (a : Int) (t s : Nat) :=
  ∀i≥a,frame x t i=frame x s i

private theorem repeatGap {x : Row} {a : Int} {t d : Nat}
    (h : same x a (t+d) t) (u : Nat) : same x a (t+d*u) t := by
  induction u with
  | zero => simp [same]
  | succ u ih =>
    intro i l
    rw [Nat.mul_succ,show t+(d*u+d)=t+d+d*u by omega,Ruler.add]
    exact (Ruler.same h (d*u) i l).trans (by rw [←Ruler.add];exact ih i l)

theorem restored (t : Nat) :
    same c.x (c.tap j) (t+slot c (j+1)) t := by
  intro i h
  have g := (shifted c (j+1) t).2 i (Int.lt_of_lt_of_le (c.decrease j) h)
  rwa [Nat.add_comm] at g

theorem oddShift (t m : Nat) :
    frame c.x (t+slot c j*(2*m+1)) (c.tap j)≠frame c.x t (c.tap j) := by
  have p := repeatGap (restored c j (t+slot c j)) m (c.tap j) (Int.le_refl _)
  rw [show slot c (j+1)=slot c j*2 by rw [slot,slot,Nat.pow_succ,Nat.mul_assoc],Nat.mul_assoc] at p
  rw [Nat.mul_add,Nat.mul_one,Nat.add_comm _ (slot c j),←Nat.add_assoc,p,Nat.add_comm]
  exact (shifted c j t).1

theorem exactGap {k : Nat} (h : c.P=2^k) (t d : Nat) :
    same c.x (c.tap j) (t+d) t ↔ slot c (j+1)∣d := by
  constructor
  · intro g
    by_cases u : d=0
    · rw [u];exact Nat.dvd_zero _
    let a := Gray.index (d-1)
    obtain ⟨m,e⟩ := Gray.boundary (d-1)
    have v : 2^a*(2*m+1)=d := by rw [←e,Nat.sub_add_cancel (by omega)]
    by_cases z : k+j<a
    · rw [←v,slot,h,←Nat.pow_add]
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _
    have f : d*2^(k+j-a)=slot c j*(2*m+1) := by
      rw [←v,slot,h,←Nat.pow_add,Nat.mul_right_comm,←Nat.pow_add,
        show a+(k+j-a)=k+j by omega]
    have r := repeatGap g (2^(k+j-a)) (c.tap j) (Int.le_refl _)
    rw [f] at r
    exact False.elim (oddShift c j t m r)
  rintro ⟨m,rfl⟩
  exact repeatGap (restored c j t) m

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Reach
