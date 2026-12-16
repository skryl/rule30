import Rule30.CouplerBadge

/-! At least one of the next three sites is free after the
first neighbor. Find such a site by bounded inspection. -/
namespace Rule30.Coupler.Badge
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Ruler (frame)
open QueueVeto.Stride (density oddPart)
set_option maxHeartbeats 340000
set_option maxRecDepth 5200
set_option Elab.async false

def occupied (s : Word) (m : Nat) :=
  (List.range m).any fun j => (crest s).tap j == -(m : Int)

def place (s : Word) :=
  if !occupied s (s.length+1) then 0 else
  if !occupied s (s.length+2) then 1 else 2

def index (s : Word) := s.length+place s+1

theorem has (s : Word) (m : Nat) : occupied s m=true ↔ ∃j,(crest s).tap j= -↑m := by
  simp only [occupied,List.any_eq_true,List.mem_range,beq_iff_eq]
  exact ⟨fun ⟨j,_,h⟩ => ⟨j,h⟩,fun ⟨j,h⟩ => ⟨j,by have := deeper s j;omega,h⟩⟩

theorem limit (s : Word) : place s≤2 := by
  unfold place
  split <;> first | omega | split <;> omega

private theorem before (c : Clock) (j k : Nat) (e : c.tap k<c.tap j) : j<k := by
  rcases Nat.lt_trichotomy j k with a|rfl|a
  · exact a
  · omega
  have := c.decreasing a
  omega

theorem free (s : Word) (h : 1≤s.length) (j : Nat) :
    (crest s).tap j≠ -↑(index s) := by
  intro e
  by_cases l : occupied s (s.length+1)=true
  · by_cases b : occupied s (s.length+2)=true
    · rw [index,place,l,b] at e
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at e
      obtain ⟨k,p⟩ := (has ..).mp l
      obtain ⟨m,q⟩ := (has ..).mp b
      have a := before (crest s) k m (by omega)
      have f := before (crest s) m j (by omega)
      have g : 1≤k := by
        by_cases z : k=0
        · rw [z,first] at p;omega
        omega
      have d := density (crest s) k 2
        (Nat.pow_le_pow_right (by decide : 0<2) g)
      by_cases r : k+2=j
      · rw [r] at d;omega
      have y := (crest s).decreasing (show k+2<j by omega)
      omega
    apply b
    apply (has ..).mpr
    refine ⟨j,?_⟩
    simp [index,place,l,b] at e
    omega
  apply l
  apply (has ..).mpr
  refine ⟨j,?_⟩
  simpa [index,place,l] using e

end Rule30.Coupler.Badge
