import Rule30.TrackMeshOrder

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

variable {P : CTS.Program}

/-- A stop bit is routed inward to auxiliary depth zero. The free
index n is the actual microtick of arrival there. -/
inductive Signal (B : Board) : Nat → State P → Nat → Prop where
  | here {s : Nat} {q : State P} (z : q.stop=true) :
      Signal B s q (stamp s q.mark+q.mark)
  | next {s t n : Nat} {q r : State P} (g : Cycle B s q t r) (v : Signal B t r n) :
      Signal B s q n

def Alarm (B : Board) (P : CTS.Program) := Signal B 0 (start P)

variable {u : Word} (h : u≠[]) {s n m : Nat} {q : State P} {c : CTS.Config P}

include h in
theorem verify (g : Aligned u s q c) (z : Signal (place u) s q n) :
    Halts CTS.next CTS.halted c := by
  induction z generalizing c with
  | here v => exact ⟨0,g.2.1.mp v⟩
  | next w _ ih =>
    have l : ¬CTS.halted c := fun e => Bool.noConfusion (w.1.symm.trans (g.2.1.mpr e))
    obtain ⟨_,_,f,y⟩ := TrackStation.step h g l
    obtain ⟨rfl,rfl⟩ := ((runStep h g l).mp w).unique f
    obtain ⟨n,r⟩ := ih y
    exact ⟨n+1,r⟩

include h in
theorem arrive (g : Aligned u s q c) (l : Halts CTS.next CTS.halted c) :
    ∃t,Signal (place u) s q t := by
  obtain ⟨n,e⟩ := l
  induction n generalizing s q c with
  | zero => exact ⟨_,Signal.here (g.2.1.mpr e)⟩
  | succ n ih =>
    by_cases f : CTS.halted c
    · exact ⟨_,Signal.here (g.2.1.mpr f)⟩
    obtain ⟨_,_,v,y⟩ := TrackStation.step h g f
    obtain ⟨_,b⟩ := ih y e
    exact ⟨_,Signal.next ((runStep h g f).mpr v) b⟩

include h in
theorem unique (g : Aligned u s q c) (x : Signal (place u) s q n)
    (y : Signal (place u) s q m) : n=m := by
  induction x generalizing c m with
  | here z =>
    cases y with
    | here => rfl
    | next v _ => have := v.1;rw [z] at this;cases this
  | next w _ ih =>
    cases y with
    | here z => have := w.1;rw [z] at this;cases this
    | next v b =>
      have l : ¬CTS.halted c := fun e => Bool.noConfusion (w.1.symm.trans (g.2.1.mpr e))
      obtain ⟨_,_,f,k⟩ := TrackStation.step h g l
      obtain ⟨rfl,rfl⟩ := ((runStep h g l).mp w).unique f
      obtain ⟨rfl,rfl⟩ := f.unique ((runStep h g l).mp v)
      exact ih k b

include h in
theorem detector (P : CTS.Program) :
    (∃n,Alarm (place u) P n) ↔ Halts CTS.next CTS.halted (CTS.initial P u) :=
  ⟨by rintro ⟨_,r⟩;exact verify h (TrackStation.boot h P) r,
    arrive h (TrackStation.boot h P)⟩

end Rule30.TrackMesh
