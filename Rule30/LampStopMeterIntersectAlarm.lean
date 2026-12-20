import Rule30.LampStopMeterIntersectBoard

/-!
A first shared element in two independently placed sets launches
a report on site 0. Sets may be infinite. Empty intersection gives
eternal silence, independently of any observation horizon.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 2048

namespace Field.Machine.Finite.Beacon.Intersect
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

variable {x : Tape} {a b c : Bool} {k n m i d : Nat} {p q : Bits}

def Shared (p q : Bits) (k : Nat) :=
  (p k && q k)=true ∧ ∀j<k,(p j && q j)=false

def date (k : Nat) := 95+150*k

theorem transmit (h : ∀j<k,(p j && q j)=false) (l : n+edge k=d) (hn : 2≤n)
    (f : Running (line (board p q) d) n i false) :
    Running (line (board p q) d) (n+96*k) (i+5*k) false := by
  induction k generalizing n i with
  | zero => exact f
  | succ k ih =>
    have g := plate p q (k:=k) (n:=n) (d:=d) (by unfold edge at *;omega)
    have m := skip hn (h _ (by omega)) g f
    rw [show n+96*(k+1)=n+96+96*k by omega,show i+5*(k+1)=i+5+5*k by omega]
    exact ih (fun _ z => h _ (by omega)) (by unfold edge at *;omega) (by omega) m

theorem arrives (h : Shared p q k) (d : Nat) :
    ∃n : Nat,d≤n ∧ 2≤n ∧ Running (line (board p q) (n+20)) n (2+5*k) false := by
  let z := d+2+96+96*k
  have y := plate p q (k:=k) (n:=d+2) (d:=z+20) (by unfold edge z;omega)
  have a := h.1
  rw [Bool.and_eq_true] at a
  rw [a.1,a.2] at y
  exact ⟨z,by unfold z;omega,by unfold z;omega,
    transmit h.2 (by unfold edge z;omega) (by omega) (start y)⟩

theorem report (h : Shared p q k) : First (board p q) (date k) false := by
  have g := recognize (west p q) (arrives h)
  rwa [show due 5 (2+5*k) false-7=date k by unfold date due;simp;omega] at g

def includeAt (p : Bits) (k : Nat) : Bits := fun j => if j=k then true else p j

theorem silent (h : ∀j,(p j && q j)=false) (t : Nat) (c : Bool) :
    ¬Signal (board p q) t c := by
  apply silence _ t c
  intro u
  have z : Shared (includeAt p u) (includeAt q u) u := by
    constructor
    · simp [includeAt]
    intro j l
    simp only [includeAt,if_neg (show j≠u by omega),h]
  refine ⟨_,_,_,?_,?_,report z⟩
  · intro j l
    apply common (k:=u) _ j (by unfold edge;omega)
    intro v e
    simp [includeAt,show v≠u by omega]
  unfold date
  omega

theorem firstShared (e : (p i && q i)=true) : ∃k,Shared p q k := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∀j<i,(p j && q j)=false
    · exact ⟨i,e,h⟩
    apply Classical.byContradiction
    intro l
    apply h
    intro j z
    cases a : (p j && q j)
    · rfl
    exact False.elim (l (ih j z a))

theorem occurs (p q : Bits) :
    (∃t c, Signal (board p q) t c) ↔ ∃k,p k=true ∧ q k=true := by
  constructor
  · rintro ⟨t,c,g⟩
    apply Classical.byContradiction
    intro e
    apply silent _ t c g
    intro j
    cases h : (p j && q j)
    · rfl
    exact False.elim (e ⟨j,by simpa only [Bool.and_eq_true] using h⟩)
  rintro ⟨k,z⟩
  obtain ⟨v,m⟩ := firstShared (p:=p) (q:=q) (i:=k) (by simpa only [Bool.and_eq_true] using z)
  exact ⟨_,_,(report m).1⟩

theorem firstWord (p q : Bits) (t : Nat) (c : Bool) :
    First (board p q) t c ↔ ∃k,Shared p q k ∧ t=date k ∧ c=false := by
  constructor
  · intro h
    obtain ⟨k,a⟩ := (occurs p q).mp ⟨_,_,h.1⟩
    obtain ⟨j,z⟩ := firstShared (p:=p) (q:=q) (i:=k) (by simpa only [Bool.and_eq_true] using a)
    exact ⟨j,z,(unique (report z) _ _).mp h⟩
  rintro ⟨k,z,rfl,rfl⟩
  exact report z

theorem code (p q : Bits) :
    (∃t, Signal (board p q) t false) ↔ ∃k,p k=true ∧ q k=true := by
  constructor
  · rintro ⟨t,e⟩
    exact (occurs p q).mp ⟨t,_,e⟩
  rintro ⟨k,z⟩
  obtain ⟨v,m⟩ := firstShared (p:=p) (q:=q) (i:=k) (by simpa only [Bool.and_eq_true] using z)
  exact ⟨_,(report m).1⟩

end Field.Machine.Finite.Beacon.Intersect

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
