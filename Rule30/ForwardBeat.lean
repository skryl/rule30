import Rule30.ForwardBeatCommand

/-!
A physical Queue pair emits the transition 'not 01, then 01'
on two consecutive short returns of the rear clock precisely at
a halt. The detector uses neither an equality of positions nor
a selector from the rear pair. It remains a passive observer
with unbounded walker positions and unbounded sampling gaps.
-/
namespace Rule30.ForwardBeat
open Rotor.Front.Pair.Compass
open Queue (data code)
open Pulse (Word)
open CTS (Program Config next halted)
open ForwardRhythm (State Start Command Live boot)
open ForwardSlice (Device device)
open ForwardLocal (serial table)
open ForwardTandem (loaded)

inductive Reports (d : Nat) (D : Device) : State → Prop
  | hear {s} : Event d D s → Reports d D s
  | follow {s t} : Command d D s t → Reports d D t → Reports d D s

def alarm (count d : Nat) (x : Row) :=
  ∃ s, Start d x s ∧ Reports d (serial count d x) s

variable {p : Program} {O n : Nat} {s : State} {c : Config p}

theorem final (h : Live O n s c) (g : halted c) :
    ∃ t, Command (data p).length (device p) s t ∧ Event (data p).length (device p) t := by
  have f := h.front
  have a := h.edge
  rw [g] at f a
  obtain ⟨u,m,k,_,_,l⟩ := f.drain
  obtain ⟨e,r,_⟩ := l.stop
  let d := (data p).length
  refine ⟨⟨u.out d,u.clock,s.marker,(s.slot+1)%p.size⟩,⟨u,false,m,k,?_,rfl,rfl⟩,
    e,r,.inl ((stop a l r).extend (first_le ..))⟩
  rw [h.slot,h.label,ForwardTandem.instruction]
  exact .done

theorem sound (h : Live O n s c) (l : Reports (data p).length (device p) s) :
    Halts next halted c := by
  induction l generalizing n c with
  | hear e => exact False.elim (silent h e)
  | follow u _ ih =>
    by_cases i : halted c
    · exact ⟨0,i⟩
    obtain ⟨t,m⟩ := ih (h.advance i u)
    exact ⟨t+1,m⟩

theorem complete (h : Live O n s c) (l : Halts next halted c) :
    Reports (data p).length (device p) s := by
  obtain ⟨t,k⟩ := l
  induction t generalizing n s c with
  | zero =>
    obtain ⟨_,u,v⟩ := final h k
    exact .follow u (.hear v)
  | succ t ih =>
    by_cases i : halted c
    · obtain ⟨_,u,v⟩ := final h i
      exact .follow u (.hear v)
    obtain ⟨_,m,j⟩ := h.step i
    exact .follow m (ih j k)

theorem correct (p : Program) (w : Word) :
    Halts next halted (CTS.initial p w) ↔
      alarm p.size (data p).length ((code p).row w) := by
  obtain ⟨s,m,h⟩ := boot p w
  rw [alarm,table,loaded]
  constructor
  · exact fun g => ⟨s,m,complete h g⟩
  rintro ⟨_,i,j⟩
  obtain rfl := m.unique i
  exact sound h j

end Rule30.ForwardBeat
