import Rule30.ForwardLoomLine

/-!
A finite installation and a continuously armed detector at site zero.
The initial row is calculated backwards only to prepare unopened stages.
The exclusion of earlier reports follows from the final left background,
including observations straddling the last write.
-/
namespace Rule30.ForwardLoom.Latch.Line
open Quick.Seven.Library.Steer
open Motor
open Signal (heard matchAt)

def duration (n : Nat) (u : Word) := count n u+ticks n
def baseRay (n : Nat) (u : Word) :=
  Landing.anchor (duration n u-1)+↑(count n u)
def endSite (n : Nat) (u : Word) := Landing.head (baseRay n u) (time n)
def row (n : Nat) (u : Word) (b : Bool) := line (baseRay n u) n u b
def size (n : Nat) (u : Word) := (pin (baseRay n u) n u).toNat+1
def encode (n : Nat) (u : Word) (b : Bool) := Landing.box (row n u b) (size n u)

variable {x : Row} {n : Nat} {u : Word} {b : Bool}

theorem geometry (n : Nat) (u : Word) :
    43*↑(duration n u)+11<endSite n u ∧
      (endSite n u-25*↑(duration n u))%137=0 := by
  have g : 0<duration n u := by unfold duration ticks;omega
  unfold endSite Landing.head baseRay Landing.anchor
  unfold duration ticks at *
  omega

theorem Present.loaded (h : Present x (baseRay n u) n u b) :
    Landing.Armed (run x (duration n u)) (endSite n u) (evaluate u b) := h.arrival

private theorem initial {t : Nat} {j : Int}
    (h : ∀ i<j, run x t i=wall j i) (i : Int) (lo : i<j-42*↑t) :
    x i=wall (j-25*↑t) i := by
  suffices ∀ (k : Nat) (s l : Int), (∀ m<l, run x k m=wall s m) →
      ∀ m<l-42*↑k, x m=wall (s-25*↑k) m from this t j j h i lo
  intro k
  induction k with
  | zero => simp [run]
  | succ k ih =>
    intro s l e m lm
    have q : ∀ j<l-42, run x k j=wall (s-25) j :=
      fun j lj => Back.synchronized (x:=run x k) e j lj
    rw [ih _ _ q m (by omega),show s-25-25*↑k=s-25*↑(k+1:Nat) by omega]

theorem Present.plate (h : Present x (baseRay n u) n u b)
    (i : Int) (hi : i≤↑(duration n u)+11) : x i=wall 0 i := by
  have e := geometry n u
  rw [initial h.loaded.rail i (by omega)]
  unfold wall base
  rw [show (i-(endSite n u-25*↑(duration n u)))%137=(i-0)%137 by omega]

theorem Present.quiet (h : Present x (baseRay n u) n u b)
    (t : Nat) (ht : t<duration n u) : ¬matchAt x t := by
  have eq (k : Nat) (le : k≤t+11) : run x k 0=run (wall 0) k 0 :=
    light_cone (fun i _ hi => h.plate i (by omega))
  rintro ⟨p,q,d⟩
  exact Signal.plateQuiet 0 t ⟨(eq _ (by omega)).symm.trans p,
    (eq _ (by omega)).symm.trans q,(eq _ (by omega)).symm.trans d⟩

theorem Present.alarm (h : Present x (baseRay n u) n u b) :
    heard x ↔ evaluate u b=true := by
  rw [← Landing.exact h.loaded (by
    have := (geometry n u).1
    have : 0<duration n u := by unfold duration ticks;omega
    omega)]
  constructor
  · rintro ⟨t,e⟩
    have lo : duration n u≤t := Nat.le_of_not_gt (fun lt => h.quiet t lt e)
    refine ⟨t-duration n u,(Signal.delay _ _).mp ?_⟩
    rwa [Nat.add_sub_of_le lo]
  rintro ⟨t,e⟩
  exact ⟨duration n u+t,(Signal.delay _ _).mpr e⟩

theorem encoded (n : Nat) (u : Word) (b : Bool) :
    Landing.machine.row (encode n u b)=row n u b := by
  apply Landing.boxed
  · intro i hi
    have p : Present (row n u b) (baseRay n u) n u b := placed _ _ _ _
    exact p.plate i (by omega)
  intro i hi
  unfold size pin at hi
  have e : pos (baseRay n u) n u+7≤far (pos (baseRay n u) n u) n := by unfold far;omega
  unfold row line
  rw [patch,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega)]

theorem installed (n : Nat) (u : Word) (b : Bool) :
    Present (Landing.machine.row (encode n u b)) (baseRay n u) n u b := by
  rw [encoded]
  exact placed _ _ _ _

theorem complete (n : Nat) (u : Word) (b : Bool) :
    heard (Landing.machine.row (encode n u b)) ↔ evaluate u b=true :=
  (installed n u b).alarm

end Rule30.ForwardLoom.Latch.Line
