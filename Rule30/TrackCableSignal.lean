import Rule30.TrackCableStep

namespace Rule30.TrackCable
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackRay (Ray depth tip)
open TrackStation (Board place bit Pass EndAt Known Fresh)
open TrackPointer (Meet Visit Repeat trips)

variable {P : CTS.Program} {start k : Nat}

/-- The next divider is one site west. A stop emitted k sites
west of the output reaches the output after k more generations. -/
inductive Signal (start : Nat) (p : Wire) : Nat → Nat → UnitState P → Nat → Prop where
  | here {k s : Nat} {q : UnitState P} (z : q.stop=true) :
      Signal start p k s q (atSite start k s+k)
  | next {k s t n : Nat} {q r : UnitState P} (g : Cycle start k p s q t r)
      (v : Signal start p (k+1) t r n) : Signal start p k s q n

def Output (start : Nat) (p : Wire) (P : CTS.Program) := Signal start p 0 0 (Boot P)

variable {u : Word} (h : u≠[]) {s n m : Nat} {q : UnitState P} {c : CTS.Config P}

include h in
theorem verify (g : Aligned u k s q c) (z : Signal start (code u) k s q n) :
    Halts CTS.next CTS.halted c := by
  induction z generalizing c with
  | here v => exact ⟨0,g.2.1.mp v⟩
  | next w _ ih =>
    have l : ¬CTS.halted c := fun e => Bool.noConfusion (w.1.symm.trans (g.2.1.mpr e))
    obtain ⟨_,_,f,y⟩ := step (start:=start) h g l
    obtain ⟨rfl,rfl⟩ := w.unique f
    obtain ⟨n,r⟩ := ih y
    exact ⟨n+1,r⟩

include h in
theorem arrive (g : Aligned u k s q c) (l : Halts CTS.next CTS.halted c) :
    ∃t,Signal start (code u) k s q t := by
  obtain ⟨n,e⟩ := l
  induction n generalizing k s q c with
  | zero => exact ⟨_,Signal.here (g.2.1.mpr e)⟩
  | succ n ih =>
    by_cases f : CTS.halted c
    · exact ⟨_,Signal.here (g.2.1.mpr f)⟩
    obtain ⟨_,_,v,y⟩ := step (start:=start) h g f
    obtain ⟨_,b⟩ := ih y e
    exact ⟨_,Signal.next v b⟩

theorem unique {p : Wire} (x : Signal start p k s q n)
    (y : Signal start p k s q m) : n=m := by
  induction x generalizing m with
  | here z =>
    cases y with
    | here => rfl
    | next v _ => have := v.1;rw [z] at this;cases this
  | next w _ ih =>
    cases y with
    | here z => have := w.1;rw [z] at this;cases this
    | next v b =>
      obtain ⟨rfl,rfl⟩ := w.unique v
      exact ih b

include h in
theorem detector (P : CTS.Program) :
    (∃n,Output (tip0 u) (code u) P n) ↔ Halts CTS.next CTS.halted (CTS.initial P u) :=
  ⟨by rintro ⟨_,r⟩;exact verify h (init h P) r,arrive h (init h P)⟩

end Rule30.TrackCable
