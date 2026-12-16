import Rule30.DrumEastLampMealyProgram

/-! A Mealy output and a four-state update on one unedited orbit.
The first marker exposes d,A,B to an arbitrary fixed local predicate.
The second marker exposes both generated state bits. The dates and
the observation path are independent of all inputs and tables. -/
namespace Rule30.DrumEast.Lamp.Branch.Mealy
open Stream.Reader (view)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000

def tick (j : Nat) := 7247+94380*j
def test (accept : Bool → Pair → Bool) (z : Row) :=
  stamp z && accept (z 46) (z 86,z 76)

variable (fs : Tables) (s : Nat → Bool) (a b : Bool) (tail : Row) (j t : Nat)

theorem clock : stamp (view (row (program fs s) a b tail) t)=true ↔ ∃j,t=tick j := by
  rw [classified]
  constructor
  · rintro ⟨i,e,h⟩
    rw [displayAt] at h
    exact ⟨i/11,by unfold tick;omega⟩
  rintro ⟨i,rfl⟩
  exact ⟨11*i,by unfold tick;omega,(displayAt ..).mpr (by omega)⟩

theorem before :
    let z := view (row (program fs s) a b tail) (tick j)
    let q := runState fs s a b j
    z 46=s j ∧ (z 86,z 76)=q ∧ z 57=xor (s j) (q.1 && q.2) := by
  have h := picture (program fs s) a b tail (11*j) ((displayAt ..).mpr (by omega))
  dsimp only at h ⊢
  have c := displayed j (s j) (display fs s j)
  rw [← program] at c
  rw [show 7247+8580*(11*j)=tick j by unfold tick;omega,trajectory,c] at h
  exact ⟨h.2.1,Prod.ext h.2.2.2.2 h.2.2.2.1,h.2.2.1⟩

/-- An arbitrary Mealy output. The fixed test sees the three current
raw bits together, even when the update later forgets them. -/
theorem hits (accept : Bool → Pair → Bool) :
    test accept (view (row (program fs s) a b tail) t)=true ↔
      ∃j,t=tick j ∧ accept (s j) (runState fs s a b j)=true := by
  rw [test,Bool.and_eq_true,clock]
  constructor
  · rintro ⟨⟨i,rfl⟩,h⟩
    obtain ⟨d,q,_⟩ := before fs s a b tail i
    exact ⟨i,rfl,by rwa [d,q] at h⟩
  rintro ⟨i,rfl,h⟩
  obtain ⟨d,q,_⟩ := before fs s a b tail i
  exact ⟨⟨i,rfl⟩,by rw [d,q,h]⟩

theorem resultClock :
    observes (view (row (program fs s) a b tail) t)=true ↔ ∃j,t=Short.tick j := by
  rw [Branch.classified]
  constructor
  · rintro ⟨i,e,h⟩
    rw [boundary] at h
    exact ⟨i/11,by unfold Short.tick;omega⟩
  rintro ⟨i,rfl⟩
  exact ⟨11*i+10,by unfold Short.tick;omega,(boundary ..).mpr (by omega)⟩

theorem after :
    let z := view (row (program fs s) a b tail) (Short.tick j)
    (z 76,z 81)=runState fs s a b (j+1) := by
  have h := Branch.picture (program fs s) a b tail (11*j+10) ((boundary ..).mpr (by omega))
  dsimp only at h ⊢
  rw [show 7247+8580*(11*j+10)=Short.tick j by unfold Short.tick;omega,
    show 11*j+10+1=11*(j+1) by omega,trajectory] at h
  exact Prod.ext h.2.1 h.2.2

theorem accepts (accept : Pair → Bool) :
    Branch.test accept (view (row (program fs s) a b tail) t)=true ↔
      ∃j,t=Short.tick j ∧ accept (runState fs s a b (j+1))=true := by
  rw [Branch.test,Bool.and_eq_true,resultClock]
  constructor
  · rintro ⟨⟨i,rfl⟩,h⟩
    exact ⟨i,rfl,by rwa [after] at h⟩
  rintro ⟨i,rfl,h⟩
  exact ⟨⟨i,rfl⟩,by rw [after,h]⟩

/-- The first two observations are related by the chosen transition.
The next input display then shows precisely these generated operands. -/
theorem reuse :
    let x := row (program fs s) a b tail
    let u := view x (tick j)
    let z := view x (Short.tick j)
    let v := view x (tick (j+1))
    (z 76,z 81)=fs j (u 46) (u 86) (u 76) ∧ (v 86,v 76)=(z 76,z 81) := by
  obtain ⟨d,q,_⟩ := before fs s a b tail j
  obtain ⟨_,y,_⟩ := before fs s a b tail (j+1)
  dsimp only
  rw [after,y,d]
  refine ⟨?_,rfl⟩
  rw [runState]
  exact congrArg (fun p : Pair => fs j (s j) p.1 p.2) q.symm

end Rule30.DrumEast.Lamp.Branch.Mealy
