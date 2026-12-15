import Rule30.ForwardWitnessEvent

/-!
The witness's physical site and the two moving front bits give
a continuous Queue halt test. A single fixed origin, a physical
meeting and finite control steer the two front clock walkers.
The external witness trajectory remains unbounded.
-/
namespace Rule30.ForwardWitness
open Rotor.Front.Pair.Compass
open Queue (data code)
open Pulse (Word)
open CTS (Program Config next halted)
open ForwardRhythm (State Start Read Command Live boot)
open ForwardSlice (Device device)
open ForwardLocal (serial table)
open ForwardTandem (loaded)

inductive Reports (d : Nat) (D : Device) : Mode → State → Prop
  | hear {m s} : Event d D m s → Reports d D m s
  | follow {m s t e} : Read d s.front s.carry e → Command d D s t →
      Reports d D (after d m e) t → Reports d D m s

def alarm (count d : Nat) (x : Row) :=
  ∃ s, Start d x s ∧ Reports d (serial count d x) .free s

variable {p : Program} {O n : Nat} {s : State} {c : Config p} {m : Mode}

theorem final (h : Live O n s c) (g : halted c) (m : Mode) :
    Reports (data p).length (device p) m s := by
  have f := h.front
  have z := h.edge
  rw [g] at f z
  obtain ⟨u,l,k,_,_,a⟩ := f.drain
  obtain ⟨v,b⟩ := tentative f z l
  by_cases y : (u.out (data p).length).lag=s.marker.port.pose.lag
  · exact .hear (detect l f.clock v (b.mpr y) _ _)
  let d := (data p).length
  let t : State := ⟨u.out d,u.clock,s.marker,(s.slot+1)%p.size⟩
  obtain ⟨e,r,_⟩ := a.stop
  obtain ⟨i,j⟩ := terminal a r
  refine .follow (t:=t) l ⟨u,false,l,k,?_,rfl,rfl⟩ (.hear (detect r a.clock i j _ _))
  rw [h.slot,h.label,ForwardTandem.instruction]
  exact .done

theorem sound (h : Live O n s c) (l : Reports (data p).length (device p) m s) :
    Halts next halted c := by
  induction l generalizing n c with
  | hear e =>
    by_cases k : halted c
    · exact ⟨0,k⟩
    exact False.elim (silent h k _ e)
  | follow _ u _ ih =>
    by_cases i : halted c
    · exact ⟨0,i⟩
    obtain ⟨t,j⟩ := ih (h.advance i u)
    exact ⟨t+1,j⟩

theorem complete (h : Live O n s c) (l : Halts next halted c) (m : Mode) :
    Reports (data p).length (device p) m s := by
  obtain ⟨t,k⟩ := l
  induction t generalizing n s c m with
  | zero => exact final h k m
  | succ t ih =>
    by_cases i : halted c
    · exact final h i m
    obtain ⟨_,r,_⟩ := h.sense
    obtain ⟨_,u,j⟩ := h.step i
    exact .follow r u (ih j _ k)

theorem correct (p : Program) (w : Word) :
    Halts next halted (CTS.initial p w) ↔
      alarm p.size (data p).length ((code p).row w) := by
  obtain ⟨s,m,h⟩ := boot p w
  rw [alarm,table,loaded]
  constructor
  · exact fun g => ⟨s,m,complete h g _⟩
  rintro ⟨_,i,j⟩
  obtain rfl := m.unique i
  exact sound h j

end Rule30.ForwardWitness
