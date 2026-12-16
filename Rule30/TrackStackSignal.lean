import Rule30.TrackStackScope

namespace Rule30.TrackStack
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackCable (Count Line Regular divide atSite)

variable {P : CTS.Program} {start k : Nat}

/-- The first empty cell supplies the external reply. A pulse
from k sites west of the outlet takes k generations to return. -/
inductive Signal (start : Nat) (p : Bits) : Nat → Nat → UnitState P → Nat → Prop where
  | here {k s : Nat} {q : UnitState P} (z : q.slots=0) :
      Signal start p k s q (atSite start k s+k)
  | next {k s t n : Nat} {q r : UnitState P} (g : Cycle p s q t r)
      (v : Signal start p (k+1) t r n) : Signal start p k s q n

def Output (start : Nat) (p : Bits) (P : CTS.Program) (n : Nat) :=
  Signal start p 0 0 (Boot P n)

variable {u : Word} (h : u≠[]) {s n m : Nat} {q : UnitState P} {c : CTS.Config P}

include h in
theorem verify (g : Aligned u k s q c) (z : Signal start (tape u) k s q n) :
    Halts CTS.next CTS.halted c := by
  induction z generalizing c with
  | here v => exact ⟨0,(empty g).mp v⟩
  | next w _ ih =>
    have l : ¬CTS.halted c := by
      intro e;have := (empty g).mpr e;have := w.1;omega
    obtain ⟨_,_,f,y⟩ := step h g l
    obtain ⟨rfl,rfl⟩ := w.unique f
    obtain ⟨n,r⟩ := ih y
    exact ⟨n+1,r⟩

include h in
theorem arrive (g : Aligned u k s q c) (l : Halts CTS.next CTS.halted c) :
    ∃t,Signal start (tape u) k s q t := by
  obtain ⟨n,e⟩ := l
  induction n generalizing k s q c with
  | zero => exact ⟨_,Signal.here ((empty g).mpr e)⟩
  | succ n ih =>
    by_cases f : CTS.halted c
    · exact ⟨_,Signal.here ((empty g).mpr f)⟩
    obtain ⟨_,_,v,y⟩ := step h g f
    obtain ⟨_,b⟩ := ih y e
    exact ⟨_,Signal.next v b⟩

theorem unique {p : Bits} (x : Signal start p k s q n)
    (y : Signal start p k s q m) : n=m := by
  induction x generalizing m with
  | here z =>
    cases y with
    | here => rfl
    | next v _ => have := v.1;omega
  | next w _ ih =>
    cases y with
    | here z => have := w.1;omega
    | next v b =>
      obtain ⟨rfl,rfl⟩ := w.unique v
      exact ih b

end Rule30.TrackStack
