import Rule30.CouplerReedFuse

/-! Observe the same ten bits on a diagnostic history. Keep every
row before an edit and then advance the changed row normally.
The comparison includes windows that cross the edit. -/
namespace Rule30.Coupler.Reed
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open QueueVeto.Contact (Onset)
open Copper
open Loop (Setup evolve)
open Flag (span entry roof pos medium rank header offset lag pin)
open Ruler (frame)
open DoubleTape (Returns)
open Duo (active negative)
open Fuse (start plate)
set_option maxRecDepth 6000
set_option exponentiation.threshold 2048

def trial (x : Row) (D : Nat) (y : Row) (t : Nat) : Row :=
  if t<D then run x t else run y (t-D)

def sees (f : Nat → Row) (t : Nat) :=
  637≤t ∧ f (t-637) (-287)=true ∧
  (∀ i∈indices, f (t-350+i) (-287)=clock i) ∧
  f (t-13) (-287)=true ∧ f t (-287)=false

variable {x y z : Row} {D t k p : Nat}

theorem column (h : ∀i≤0, y i=run x D i) (l : t≤D+287) :
    trial x D y t (-287)=run x t (-287) := by
  rw [trial]
  split
  · rfl
  rename_i e
  conv => rhs;rw [show t=D+(t-D) by omega,run_add]
  exact light_cone fun i _ g => h i (by omega)

private theorem earlier (u : ∀t<D+13, ¬report x t) (h : ∀i≤0, y i=run x D i)
    (l : sees (trial x D y) t) : D+13≤t := by
  apply Nat.le_of_not_gt
  intro q
  apply u t q
  obtain ⟨e,g,f,i,j⟩ := l
  refine ⟨e,?_,?_,?_,?_⟩
  · rw [←column h (by omega)];exact g
  · intro r a
    have : r≤11 := by simp [indices] at a;omega
    rw [←column h (by omega)];exact f r a
  · rw [←column h (by omega)];exact i
  rw [←column h (by omega)];exact j

private theorem later (g : ∀u≤k, run y u (-287)=run z u (-287))
    (l : D≤t) (w : t≤D+k) : trial x D y t (-287)=run z (t-D) (-287) := by
  rw [trial,if_neg (by omega),g _ (by omega)]

private theorem failed (u : ∀t<D+13, ¬report x t) (h : ∀i≤0, y i=run x D i)
    (g : ∀u≤k, run y u (-287)=run z u (-287)) (w : t≤D+k)
    (l : sees (trial x D y) t) :
    ∃v, v+13=t-D ∧ run z (v+13) (-287)≠run z v (-287) := by
  have e := earlier u h l
  refine ⟨t-13-D,by omega,?_⟩
  rw [show t-13-D+13=t-D by omega,←later (x:=x) g (by omega) w,
    ←later (x:=x) g (t:=t-13) (by omega) (by omega),l.2.2.2.1,l.2.2.2.2]
  decide

theorem trialQuiet (u : ∀t<D+13, ¬report x t) (h : ∀i≤0, y i=run x D i)
    (g : ∀u≤k, run y u (-287)=run z u (-287)) (l : Lower z 0 p) (e : Off z 0)
    (w : t≤D+k) : ¬sees (trial x D y) t := by
  intro r
  obtain ⟨v,_,a⟩ := failed u h g w r
  exact repeats l e 7 ⟨v,a⟩

theorem trialFirst (u : ∀t<D+13, ¬report x t) (h : ∀i≤0, y i=run x D i)
    (g : ∀u≤k+904, run y u (-287)=run z u (-287))
    (l : trace z 0 p k) (e : Pulse (run z k) 0) (v : 0<k) (r : p+k=76) :
    Onset (sees (trial x D y)) (D+(k+904)) := by
  have a : Prepared z 0 := by
    intro t b
    have := b.1;omega
  have w := (first a l e v r (fun i _ => by rw [Nat.zero_add])).1.1
  rw [Nat.zero_add] at w
  constructor
  · refine ⟨by omega,?_,?_,?_,?_⟩
    · rw [later g (by omega) (by omega),show D+(k+904)-637-D=k+904-637 by omega]
      exact w.2.1
    · intro i s
      have : i≤11 := by simp [indices] at s;omega
      rw [later g (by omega) (by omega),show D+(k+904)-350+i-D=k+904-350+i by omega]
      exact w.2.2.1 i s
    · rw [later g (by omega) (by omega),show D+(k+904)-13-D=k+904-13 by omega]
      exact w.2.2.2.1
    rw [later g (by omega) (by omega),Nat.add_sub_cancel_left]
    exact w.2.2.2.2
  intro t f b
  obtain ⟨j,m,n⟩ := failed u h g (by omega) b
  obtain ⟨j₁,j₂⟩ := deliver l e 7
  exact n ((missing (downstream (l.1 0 v).1 7) j₁ j₂ (by omega) (by omega)).2.2.2 j (by omega))

end Rule30.Coupler.Reed
