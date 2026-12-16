import Rule30.TrackMeshTimer

namespace Rule30.TrackMesh
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh Choose)
open TrackStation (Aligned State start)

def Ready (B : Board) (w : Word) (a q n : Nat) (stop : Bool) :=
  if w=[] then n=a ∧ (stop=true ↔ Fresh B a)
  else Timer B a q w n ∧ stop=false

variable {P : CTS.Program} {u : Word} (h : u≠[])
variable {s a j n : Nat} {q r : State P} {c : CTS.Config P} {v w : Word} {z : Bool}

def Cycle (B : Board) (s : Nat) (q : State P) (n : Nat) (r : State P) :=
  q.stop=false ∧ r.phase=turn (P:=P) q.phase ∧
    ∃i b t,Choose B s q.mark i b t r.mark ∧
      Ready B (if b then P.rules q.phase else []) t r.mark n r.stop

include h in
theorem same (e : epoch u+a=launch j v) (p : 0<j) :
    Ready (place u) w a (depth j) n z ↔ TrackStation.Finish (place u) w a n z := by
  unfold Ready TrackStation.Finish
  split <;> rename_i l
  · rfl
  rw [exactTimer h e p l]
  have d := TrackStation.arrive h e l
  exact and_congr ⟨by rintro rfl;exact d,fun f => f.unique d⟩ Iff.rfl

include h in
theorem atFront (g : Aligned u s q c) (l : ¬CTS.halted c)
    {i t : Nat} {b : Bool} (y : Choose (place u) s q.mark i b t r.mark) :
    Ready (place u) w t r.mark n z ↔ TrackStation.Finish (place u) w t n z := by
  obtain ⟨_,_,j,f,d⟩ := g
  cases c with
  | mk m v =>
    cases v with
    | nil => exact False.elim (l rfl)
    | cons k v =>
      change epoch u+s=launch j (k::v) at d
      obtain ⟨x,l⟩ := TrackStation.selected h d
      rw [f] at y
      obtain ⟨_,_,z',u'⟩ := y.unique x
      rw [u',z']
      exact same h l (by omega)

include h in
theorem runStep (g : Aligned u s q c) (l : ¬CTS.halted c) :
    Cycle (place u) s q n r ↔ TrackStation.Cycle (place u) s q n r := by
  constructor
  · rintro ⟨f,j,i,b,t,k,w⟩
    exact ⟨f,j,i,b,t,k,(atFront h g l k).mp w⟩
  rintro ⟨f,j,i,b,t,k,w⟩
  exact ⟨f,j,i,b,t,k,(atFront h g l k).mpr w⟩

end Rule30.TrackMesh
