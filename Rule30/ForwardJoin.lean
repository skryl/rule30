import Rule30.ForwardJoinPhysical

/-!
A continuous local alarm on the original Queue encoding.
The two labelled right sensors must occupy one physical cell
and that cell must be zero. No steering information reaches
the alarm. The moving sensors are still external to Rule 30.
-/
namespace Rule30.ForwardJoin
open Rotor.Front.Pair.Compass
open Queue (data code)
open Pulse (Word)
open CTS (Program Config next halted)
open ForwardRhythm (State Start Live boot)
open ForwardSlice (device)
open ForwardLocal (serial table)
open ForwardTandem (loaded)

def alarm (count d : Nat) (x : Row) :=
  Setup d x ∨ ∃ s, Start d x s ∧ Reports d (serial count d x) s

variable {p : Program} {O n : Nat} {s : State} {c : Config p}

theorem sound (h : Live O n s c) (l : Reports (data p).length (device p) s) :
    Halts next halted c := by
  induction l generalizing n c with
  | hear e =>
    by_cases k : halted c
    · exact ⟨0,k⟩
    exact False.elim (silent h k e)
  | follow u _ ih =>
    by_cases i : halted c
    · exact ⟨0,i⟩
    obtain ⟨t,j⟩ := ih (h.advance i u)
    exact ⟨t+1,j⟩

theorem complete (h : Live O n s c) (l : Halts next halted c) :
    Reports (data p).length (device p) s := by
  obtain ⟨t,k⟩ := l
  induction t generalizing n s c with
  | zero => exact final h k
  | succ t ih =>
    by_cases i : halted c
    · exact final h i
    obtain ⟨_,u,j⟩ := h.step i
    exact .follow u (ih j k)

theorem correct (p : Program) (w : Word) :
    Halts next halted (CTS.initial p w) ↔
      alarm p.size (data p).length ((code p).row w) := by
  obtain ⟨s,m,h⟩ := boot p w
  rw [alarm,table,loaded,or_iff_right (setup p w)]
  constructor
  · exact fun g => ⟨s,m,complete h g⟩
  rintro ⟨_,i,j⟩
  obtain rfl := m.unique i
  exact sound h j

end Rule30.ForwardJoin
