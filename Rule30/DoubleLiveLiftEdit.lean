import Rule30.DoubleLiveLiftBound

/-!
The direction write is causally reused. At the original launch
time one edited bit suffices to select the opposite transfer,
with every higher data ray unchanged. Both histories give valid
register tests throughout the following leg.
-/
namespace Rule30.Two.Lift
open Ruler (frame front add)
open Ladder (Field Tail beat P combine)
open Rotor.Front.Pair.Compass
open LiveCycle.Relay (flipped)

variable {r q : Nat → Int} {x y : Row} {d a : Int} {t i j n k : Nat} {o : Bool}

theorem higher (h : Field r x) (f : Field q y) (e : Rightmost y x (r i)) (l : j<i) :
    q j=r j ∧ y (q j)=x (r j) := by
  have b := h.rays.earlier l
  have u := front e (310*2^j)
  have g : q j=r j := by
    apply (f.rays j).unique
    exact ⟨by rw [u.2 _ b,e.2 _ b];exact (h.rays j).1,
      fun a v => by rw [u.2 _ (by omega),e.2 _ (by omega),(h.rays j).2 _ v]⟩
  exact ⟨g,by rw [g,e.2 _ b]⟩

theorem Stored.untouched (h : Stored r x n o) (f : Field q y)
    (e : Rightmost y x (r (level n i))) : Stored q y n o := by
  have g (j : Nat) (l : j<level n i) := (higher h.field f e l).2
  exact ⟨f,fun j l => (g _ (by unfold level;omega)).trans (h.prefix_ones _ l),
    (g _ (by unfold level;omega)).trans h.stop,(g _ (by unfold level;omega)).trans h.marker⟩

theorem Hold.edited (h : Hold x n a o k) (e : Rightmost y x a) :
    Hold y n a (!o) k := by
  have z (t : Nat) : slow y n t a=(!slow x n t a) :=
    (show ∀ a b : Bool, a≠b → a=(!b) by decide) _ _ (front e _).1
  exact ⟨fun t l => by rw [z,h.1 _ l],by rw [z,h.2]⟩

theorem Window.redirect (h : Window r x i n false (2*n)) (f : Field q y)
    (e : Rightmost y x (r (level n i))) :
    (∀ j≤level n i, q j=r j) ∧ Window q y i n true (2*n) := by
  have g := h.data.field.same_tap f e
  refine ⟨?_,Window.start (h.data.untouched f e) h.pos h.odd h.short ?_⟩
  · intro j l
    by_cases a : j=level n i
    · rw [a,g]
    exact (higher h.data.field f e (by omega : j<level n i)).1
  rw [g]
  exact h.raw.edited e

theorem Window.forward (h : Window r x i n o k) (t : Nat) (g : t≤k) :
    Window r (slow x n t) i n o (k-t) := by
  have a := h.short
  have b := h.valid
  refine ⟨h.data.fixed _,h.pos,h.odd,h.short,by omega,h.raw.forward _ g,?_⟩
  intro u
  rw [←slow_add,show t+(P i+(k-t)-2*n)=P i+k-2*n by omega]
  exact h.mirror u

theorem Window.pair (h : Window r x i n false (2*n)) (f : Field q y)
    (e : Rightmost y x (r (level n i))) (t : Nat) (l : t≤2*n) :
    let a := r (level n i)
    let u := slow x n t
    let v := slow y n t
    Rightmost v u a ∧
    read r (level n i) u=Ladder.state n false (2*n-t) ∧
    read q (level n i) v=Ladder.state n true (2*n-t) ∧
    flag u n a=decide (t=2*n) ∧ flag v n a=decide (t=2*n) := by
  obtain ⟨g,w⟩ := h.redirect f e
  have b := h.forward _ l
  have c := w.forward _ l
  have z := c.raw.zero.1
  rw [g _ (Nat.le_refl _)] at z
  exact ⟨front e _,b.readback,c.readback,b.raw.zero.1.trans (decide_eq_decide.mpr (by omega)),
    z.trans (decide_eq_decide.mpr (by omega))⟩

def waitFor (i n : Nat) := stride n*(P i-2*n)
def change (x : Row) (a : Int) (i n : Nat) :=
  beat (LiveCycle.Relay.flip (slow x n 1) a) (waitFor i n-stride n)

theorem Window.later (h : Window r x i n o k) : stride n<waitFor i n := by
  have b := h.short
  have p := h.pos
  have g : 1<P i-2*n := by
    cases i with
    | zero => rw [P,Nat.pow_zero] at b;omega
    | succ i => rw [P,Nat.pow_succ] at b ⊢;omega
  simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left g (stride_pos n)

theorem Window.edit (h : Window r (frame x t) i n true 0) (z : Tail x d) :
    let a := r (level n i)
    let v := change (frame x t) a i n
    let u := beat (frame x t) (waitFor i n)
    Window r u i n false (2*n) ∧ Rightmost v u a ∧
      slow (frame x t) n 1 a=false ∧ LiveCycle.Relay.flip (slow (frame x t) n 1) a a=true ∧
      ∃ q, (∀ j≤level n i, q j=r j) ∧ Window q v i n true (2*n) := by
  let a := r (level n i)
  have p := h.later
  have e := front (flipped (slow (frame x t) n 1) a) (310*(waitFor i n-stride n))
  change Rightmost (change (frame x t) a i n)
    (beat (slow (frame x t) n 1) (waitFor i n-stride n)) a at e
  rw [slow,Nat.mul_one,←combine,show stride n+(waitFor i n-stride n)=waitFor i n by omega] at e
  have l := h.data.field.below (Pulse.dark z.dark t).2 (level n i)
  obtain ⟨q,f⟩ := z.edited (t+310*(stride n*1)) l (k:=waitFor i n-stride n) (by omega)
  rw [add] at f
  have v : slow (frame x t) n 1 a=false := h.raw.zero.2
  have g := h.reverse.2.1
  refine ⟨g,e,v,?_,q,g.redirect f e⟩
  rw [LiveCycle.Relay.flip,decide_eq_true rfl]
  change (slow (frame x t) n 1 a ^^ true)=true
  rw [v];rfl

end Rule30.Two.Lift
