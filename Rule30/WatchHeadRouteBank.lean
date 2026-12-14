import Rule30.WatchHeadRouteSignal

/-!
An early NAND controls every subsequent level of the bank, with
one explicit instance where the two timings access the same physical
record for all controls and both initial values.
-/
namespace Rule30.HeadRoute
open Ruler (frame add)
open HeadContact (probe write Reaches Stops)

variable {a b : Bool} {i : Nat} {x : Row}

/-- In every round a NAND participates in the early write.
Its complement is the branch bit that selects the timing of
the next read of the deeper record. -/
theorem Ready.program (h : Ready a b i x) (far : 17≤gap i) (m : Nat) :
    let y := frame x (period a b i*m)
    let u := frame y 5 (-7)
    let w := frame y (writeAt (gap i)) (ray i)
    let z := frame y (spacing i)
    let t := if w then 2*spacing i else spacing i
    let r := frame y t
    u=(!(y 1 && y 2)) ∧ w=(!u) ∧ probe z 0 (gap i)=w ∧
    (Stops z 0 (gap i) ↔ w=true) ∧
    (Reaches z 0 (depth a b i) ↔ w=false) ∧
    Ready a b i r ∧
    probe r 0 (depth a b i)=write y 0 (depth a b i) ∧
    write y 0 (depth a b i)=(!probe y 0 (depth a b i)) := by
  have q := h.always m
  obtain ⟨p,v,c⟩ := q.loaded.link far
  obtain ⟨u,_,l,k⟩ := q.branch
  obtain ⟨_,d,e⟩ := q.loaded.controls
  refine ⟨?_,?_,c,l,k,?_⟩
  · rw [d,e,p]
  · rw [v,q.zero,Bool.false_xor]
  dsimp only
  rw [u]
  exact ⟨q.cycle.1,q.cycle.2.2⟩

/-- At a fixed double period the deeper record is toggled
precisely when the intermediate gate was set. -/
theorem Ready.effect (h : Ready a b i x) :
    let w := frame x (writeAt (gap i)) (ray i)
    let z := frame x (2*spacing i)
    Ready a b i z ∧ z (-↑(depth a b i))=(x (-↑(depth a b i)) ^^ w) := by
  dsimp only
  rw [h.branch.1]
  cases p : (a && b)
  · have u : 2*spacing i=period a b i+period a b i := by
      rw [period,p,if_neg (by decide),Nat.two_mul]
    rw [u,add]
    have v := h.cycle.1.cycle
    exact ⟨v.1,by rw [v.2.1,h.cycle.2.1];simp⟩
  have u : 2*spacing i=period a b i := by rw [period,p];rfl
  rw [u]
  exact ⟨h.cycle.1,by rw [h.cycle.2.1];simp⟩

/-- At index eight only the two literal controls change between
programs. The decision and data positions are identical. -/
theorem wide (a b : Bool) (h : ∀ k> -25, x k=command a b k) :
    let q := frame x 5 (-7)
    let w := frame x 14 (-23)
    let y := frame x 14 (-25)
    let t : Nat := if w then 1024 else 512
    q=(!(a && b)) ∧ w=(!q) ∧ y=(x (-25) ^^ w) ∧
    probe (frame x 512) 0 23=w ∧
    (Stops (frame x 512) 0 23 ↔ w=true) ∧
    (Reaches (frame x 512) 0 25 ↔ w=false) ∧
    probe (frame x t) 0 25=(!x (-25)) ∧
    frame x 1024 (-25)=y ∧
    (∀ k> -25, frame x t k=command a b k) := by
  have d : depth a b 8=25 := by simp [depth,farDepths]
  have r : Ready a b 8 x := ready_iff.mpr (by rw [d];exact h)
  have s : Loaded a b 9 x := by rw [Loaded,ray,farDepths.2];exact h
  have p := r.loaded.link (by rw [farDepths.1];decide)
  have v := s.link (by rw [farDepths.2];decide)
  have e := r.branch
  have f := r.cycle
  have z := s.gate
  dsimp only at p v e f ⊢
  rw [r.zero,Bool.false_xor,ray,farDepths.1] at p
  rw [ray,farDepths.2] at v z
  rw [ray,farDepths.1,d] at e
  have m := ready_iff.mp f.1
  rw [d,period] at m
  have k := HeadContact.Train.Armed.read f.1
  rw [site,length,show (train a b).site=0 by rfl,d] at k
  rw [d] at f
  rw [f.2.1,period] at k
  have u : frame x 14 (-23)=(a && b) := e.1
  have l : frame x 14 (-23)=(!frame x 5 (-7)) := p.2.1
  have c : frame x 14 (-25)=(x (-25) ^^ (!frame x 5 (-7))) := v.2.1
  refine ⟨p.1,l,by rw [l,c],e.2.1,e.2.2.1,e.2.2.2,?_,?_,?_⟩
  · rw [u];exact k
  · rw [c,←l,u];exact z
  rw [u];exact m

end Rule30.HeadRoute
