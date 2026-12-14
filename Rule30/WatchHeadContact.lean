import Rule30.WatchHeadBoundary
import Rule30.Ruler

/-!
A uniform nearest-one scan in Rule 30. An initial 1 at s sends a
left-going front through a blank interval of arbitrary length. At tick t
the front tests distance 2t at its right cell, then distance 2t+1 at its
left cell. On each ray it reaches, including the stopping ray, the
complement of the old bit appears by the end of the crossing.

There is no upper bound on the search in these definitions. They
describe events in the ordinary orbit, with no input during the run.
-/
namespace Rule30.HeadContact
open Ruler (frame origin)

def probe (x : Row) (s : Int) (k : Nat) :=
  let b := frame x (k/2) (s-↑k)
  if k%2=0 then !b else b

def write (x : Row) (s : Int) (k : Nat) := frame x ((k+1)/2) (s-↑k)

def Reaches (x : Row) (s : Int) (k : Nat) : Prop :=
  ∀ j, 0<j → j<k → probe x s j=false

def Stops (x : Row) (s : Int) (k : Nat) : Prop :=
  Reaches x s k ∧ probe x s k=true

def Clear (x : Row) (s : Int) (k : Nat) : Prop :=
  ∀ i, s-↑k<i → i<s → x i=false

variable {x : Row} {s : Int} {k : Nat}

/-- The two tests at positive time t are literal cells at s-t and
s-t-1. The right cell is tested for 0 and the left cell for 1. -/
theorem pair (x : Row) (s : Int) (t : Nat) :
    probe x s (2*t)=(!run x t (s-↑t)) ∧
    probe x s (2*t+1)=run x t (s-↑t-1) := by
  unfold probe frame
  rw [show 2*t/2=t by omega,show (2*t+1)/2=t by omega,
    show s-↑(2*t:Nat)+↑t=s-↑t by omega,
    show s-↑(2*t+1:Nat)+↑t=s-↑t-1 by omega]
  simp [show (2*t)%2=0 by omega,show (2*t+1)%2=1 by omega]

theorem Clear.short (c : Clear x s k) {j : Nat} (h : j≤k) : Clear x s j :=
  fun i l r => c i (by omega) r

private theorem even (c : Clear x s k) (p : x s=true) (pos : 0<k) (e : k%2=0) :
    frame x (k/2) (s-↑k)=(!x (s-↑k)) := by
  have a : s-↑k+2*↑(k/2:Nat)=s := by omega
  rw [frame,HeadBoundary.clear (by omega) (fun i lo hi => c i lo (by omega)),a,p]
  simp

private theorem odd (c : Clear x s k) (o : k%2=1) :
    frame x (k/2) (s-↑k)=x (s-↑k) := by
  by_cases e : k/2=0
  · rw [e,origin]
  rw [frame,HeadBoundary.clear (by omega) (fun i lo hi => c i lo (by omega)),
    c (s-↑k+2*↑(k/2:Nat)) (by omega) (by omega)]
  simp

/-- When the preceding interval is clear the test reads exactly the
old bit, with no assumption on the rest of the row. -/
theorem Clear.read (c : Clear x s k) (p : x s=true) (pos : 0<k) :
    probe x s k=x (s-↑k) := by
  unfold probe
  by_cases e : k%2=0
  · simp [e,even c p pos e]
  simp [e,odd c (by omega)]

/-- The pulse toggles the bit on its own right-going storage ray.
Odd distances take one further tick after the test. -/
theorem Clear.complement (c : Clear x s k) (p : x s=true) (pos : 0<k) :
    write x s k=(!x (s-↑k)) := by
  unfold write
  by_cases e : k%2=0
  · rw [show (k+1)/2=k/2 by omega,even c p pos e]
  have r : frame x (k/2) (s-↑k+1)=true := by
    by_cases d : k=1
    · rw [d,show (1:Nat)/2=0 by decide,origin,Int.natCast_one,Int.sub_add_cancel,p]
    have b := even (c.short (show k-1≤k by omega)) p (by omega) (by omega)
    rw [show (k-1)/2=k/2 by omega,show s-↑(k-1:Nat)=s-↑k+1 by omega,
      c _ (by omega) (by omega)] at b
    exact b
  have l := odd c (by omega)
  unfold frame at l r ⊢
  rw [show (k+1)/2=k/2+1 by omega,run,step,
    show s-↑k+↑(k/2+1:Nat)-1=s-↑k+↑(k/2:Nat) by omega,
    show s-↑k+↑(k/2+1:Nat)=s-↑k+1+↑(k/2:Nat) by omega,l,r]
  simp [localRule]

theorem reaches_iff (p : x s=true) : Reaches x s k ↔ Clear x s k := by
  constructor
  · induction k with
    | zero => intro _ i l r; omega
    | succ k ih =>
      intro h
      have c := ih (fun j a b => h j a (by omega))
      intro i l r
      by_cases e : i=s-↑k
      · rw [e,←c.read p (by omega),h k (by omega) (by omega)]
      exact c i (by omega) r
  intro c j a b
  rw [(c.short (by omega : j≤k)).read p a]
  exact c _ (by omega) (by omega)

theorem stops_iff (p : x s=true) (pos : 0<k) :
    Stops x s k ↔ Clear x s k ∧ x (s-↑k)=true := by
  rw [Stops,reaches_iff p]
  exact and_congr_right fun c => by rw [c.read p pos]

/-- The first departure from 01 is the collision time. A right 0
identifies even distance, a right 1 and left 1 identify odd distance.
At tick 0 only the left probe is new. -/
theorem Stops.contact (p : x s=true) (h : Stops x s k) :
    (∀ t<k/2, run x t (s-↑t-1)=false ∧ run x t (s-↑t)=true) ∧
    (if k%2=0 then run x (k/2) (s-↑(k/2:Nat))=false
     else run x (k/2) (s-↑(k/2:Nat)-1)=true ∧ run x (k/2) (s-↑(k/2:Nat))=true) := by
  have a (t : Nat) (ht : 2*t<k) : run x t (s-↑t)=true := by
    by_cases z : t=0
    · simpa [z,run]
    have u := h.1 (2*t) (by omega) ht
    simpa [(pair x s t).1] using u
  constructor
  · intro t ht
    exact ⟨(pair x s t).2.symm.trans (h.1 _ (by omega) (by omega)),a t (by omega)⟩
  have z := h.2
  split
  · have w := (pair x s (k/2)).1
    rw [show 2*(k/2)=k by omega,z] at w
    simpa using w.symm
  have w := (pair x s (k/2)).2
  rw [show 2*(k/2)+1=k by omega,z] at w
  exact ⟨w.symm,a _ (by omega)⟩

theorem Stops.unique {l : Nat} (hk : 0<k) (hl : 0<l)
    (a : Stops x s k) (b : Stops x s l) : k=l := by
  by_cases e : k<l
  · have h := b.1 _ hk e
    rw [a.2] at h
    contradiction
  by_cases f : l<k
  · have h := a.1 _ hl f
    rw [b.2] at h
    contradiction
  omega

end Rule30.HeadContact
