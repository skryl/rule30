import Rule30.WatchHeadRouteGate

/-!
The result of one gate chooses whether the next launch reaches a
deeper record. The record is a free input. The chosen return time is
one or two gate periods. The entire controller repeats on either path.
-/
namespace Rule30.HeadRoute
open Ruler (frame same)
open HeadContact (probe write Reaches Stops reaches_iff)

def level (a b : Bool) (i : Nat) := if a && b then i+1 else i

def depth (a b : Bool) (i : Nat) :=
  if a && b then gap (i+1) else gap i+2

def period (a b : Bool) (i : Nat) :=
  if a && b then 2*spacing i else spacing i

def Ready (a b : Bool) (i : Nat) (x : Row) :=
  (train a b).Armed (level a b i) x

theorem length (a b : Bool) (i : Nat) :
    (train a b).distance (level a b i)=depth a b i := by
  rw [distance,depth,level];split <;> rfl

theorem deep (a b : Bool) (i : Nat) : gap i<depth a b i := by
  have u := farther (show i<i+1 by omega)
  unfold depth;split <;> omega

theorem time (a b : Bool) (i : Nat) :
    (train a b).spacing (level a b i)=period a b i := by
  change 2*2^(level a b i)=_
  rw [level,period,spacing,Nat.pow_succ,Nat.mul_comm (2^i)]
  split
  · rw [Nat.pow_succ,Nat.mul_comm (2^i)]
  rfl

theorem site (a b : Bool) (i : Nat) :
    (train a b).ray (level a b i)= -↑(depth a b i) := by
  rw [HeadContact.Train.ray,length,show (train a b).site=0 by rfl,Int.zero_sub]

variable {a b : Bool} {i : Nat} {x y : Row}

theorem ready_iff :
    Ready a b i x ↔ ∀ k> -↑(depth a b i), x k=command a b k := by
  rw [Ready,HeadContact.Train.Armed,site];rfl

theorem Ready.loaded (h : Ready a b i x) : Loaded a b i x := by
  intro k hk
  exact ready_iff.mp h k (by have := deep a b i;unfold ray at hk;omega)

theorem Ready.zero (h : Ready a b i x) : x (ray i)=false :=
  (ready_iff.mp h _ (by have := deep a b i;unfold ray;omega)).trans (clear a b i)

/-- Every two ticks is a potential launch. This classifies all
visits, including when the deep bit and all lower data are arbitrary. -/
theorem Ready.schedule (h : Ready a b i x) (m : Nat) :
    Reaches (frame x (2*m)) 0 (depth a b i) ↔ 2^level a b i ∣ m := by
  have k := (train a b).scheduled m (level a b i)
  rw [length] at k
  have u := (train a b).pulse m
  change frame (command a b) (2*m) 0=true at u
  change Reaches (frame (command a b) (2*m)) 0 (depth a b i) ↔ _ at k
  have eq (j : Int) (l : 0-↑(depth a b i)<j) :
      frame x (2*m) j=frame (command a b) (2*m) j :=
    same (a:= -↑(depth a b i)+1) (fun r p => ready_iff.mp h r (by omega)) _ j (by omega)
  have pulse := (eq 0 (by have := deep a b i;omega)).trans u
  rw [←k,reaches_iff pulse,reaches_iff u]
  exact ⟨fun t j l r => (eq j l).symm.trans (t j l r),fun t j l r => (eq j l).trans (t j l r)⟩

/-- A local read of the computed bit determines whether the very
next ray is reached. This law also holds for either replacement
value at the gate output in the dependency test. -/
theorem Loaded.next (h : Loaded a b i x) :
    (Stops x 0 (gap i) ↔ x (ray i)=true) ∧
    (Reaches x 0 (gap i+1) ↔ x (ray i)=false) := by
  have g : HeadContact.Clear x 0 (gap i) := by
    intro j l r
    rw [Int.zero_sub] at l
    exact (h _ l).trans ((fields a b).2.2.2 _ (.inl r))
  have k : Reaches x 0 (gap i) := (reaches_iff h.controls.1).2 g
  rw [Stops,h.read]
  refine ⟨and_iff_right k,?_,?_⟩
  · intro v
    rw [←h.read]
    exact v _ (positive i) (by omega)
  intro v j l r
  by_cases q : j=gap i
  · rwa [q,h.read]
  exact k j l (by omega)

theorem Ready.branch (h : Ready a b i x) :
    let z := frame x (spacing i)
    let w := frame x (writeAt (gap i)) (ray i)
    w=(a && b) ∧ probe z 0 (gap i)=w ∧
    (Stops z 0 (gap i) ↔ w=true) ∧
    (Reaches z 0 (depth a b i) ↔ w=false) := by
  have r := h.loaded
  have w : frame x (writeAt (gap i)) (ray i)=(a && b) := by
    rw [r.write,r.read,h.zero,apply];simp
  refine ⟨w,r.cycle.2.1,?_,?_⟩
  · dsimp only
    rw [r.back.next.1,←r.back.read,r.cycle.2.1]
  dsimp only
  rw [w,spacing,Nat.pow_succ,Nat.mul_comm (2^i),h.schedule,level]
  cases p : (a && b)
  · simp
  simp only [↓reduceIte,Bool.true_eq_false,iff_false]
  intro u
  have z := Nat.le_of_dvd (Nat.two_pow_pos i) u
  rw [Nat.pow_succ] at z
  have := Nat.two_pow_pos i
  omega

/-- Both choices return to the same physical interface, with the
complement of the old deep bit. -/
theorem Ready.cycle (h : Ready a b i x) :
    let z := frame x (period a b i)
    let j : Int := -↑(depth a b i)
    Ready a b i z ∧ z j=(!x j) ∧
    probe z 0 (depth a b i)=write x 0 (depth a b i) ∧
    write x 0 (depth a b i)=(!probe x 0 (depth a b i)) := by
  have u := HeadContact.Train.Armed.cycle h
  have v := HeadContact.Train.Armed.toggle h
  rw [time,length] at u
  rw [time,site] at v
  exact ⟨u.1,v,u.2⟩

theorem Ready.always (h : Ready a b i x) (m : Nat) :
    Ready a b i (frame x (period a b i*m)) := by
  rw [←time]
  exact HeadContact.Train.Armed.always h _

/-- The stored result selects the *first* subsequent visit, at a
time depending on the computed value. -/
theorem Ready.first (h : Ready a b i x) :
    let w := frame x (writeAt (gap i)) (ray i)
    let t := if w then 2*spacing i else spacing i
    Reaches (frame x t) 0 (depth a b i) ∧
    ∀ m, 0<m → 2*m<t → ¬Reaches (frame x (2*m)) 0 (depth a b i) := by
  dsimp only
  rw [h.branch.1]
  change Reaches (frame x (period a b i)) 0 (depth a b i) ∧
    ∀ m, 0<m → 2*m<period a b i → ¬Reaches (frame x (2*m)) 0 (depth a b i)
  rw [←time]
  change Reaches (frame x (2*2^level a b i)) 0 (depth a b i) ∧ _
  refine ⟨(h.schedule _).2 (Nat.dvd_refl _),?_⟩
  intro m p l r
  change 2*m<2*2^level a b i at l
  have := Nat.le_of_dvd p ((h.schedule _).1 r)
  omega

/-- An early write can cause a different route on its own. This
comparison of two continuations is separate from the autonomous run. -/
theorem Loaded.dependency (h : Loaded a b i x)
    (above : ∀ j>ray i, y j=frame x (writeAt (gap i)) j) :
    let z := frame y (spacing i-writeAt (gap i))
    (Stops z 0 (gap i) ↔ y (ray i)=true) ∧
    (Reaches z 0 (gap i+1) ↔ y (ray i)=false) := by
  obtain ⟨k,q⟩ := h.transfer above
  rw [k.read] at q
  dsimp only
  exact q ▸ k.next

end Rule30.HeadRoute
