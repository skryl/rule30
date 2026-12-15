import Rule30.ForwardWitnessMeeting

/-!
Test at every actual tick, including write trips. A tick shared
by two commands belongs to the command ending there. No elapsed
time, speed, mode or delayed half appears in the flash test.
-/
namespace Rule30.ForwardWitness
open Rotor.Front.Pair.Compass
open Queue (data)
open CTS (Program Config halted)
open ForwardLocal (now)
open ForwardRhythm (Read Hit State Emit Live width)
open ForwardTandem (item)
open ForwardSlice (Device device)
open ForwardBeat (raw clear)

def during (d : Nat) (D : Device) (s : State) (e : Hit) (t : Nat) :=
  t≤finish d s.front e ∨
    ∃ b x z, e.bit=some b ∧ Emit d (item D s.slot b) (e.out d) s.marker x z ∧
      now d s.front+t≤now d x

def Event (d : Nat) (D : Device) (m : Mode) (s : State) :=
  ∃ e t, Read d s.front s.carry e ∧ 0<t ∧ during d D s e t ∧ active d m s e t

variable {p : Program} {d n O t : Nat} {s : State} {c : Config p}
  {D : Device} {m : Mode} {e : Hit}

theorem detect (h : Read d s.front s.carry e) (u : s.carry=width d n)
    (v : 0<e.short) (k : raw (e.out d) 0≠clear) (D : Device) (m : Mode) :
    Event d D m s := by
  rw [u] at h
  have p := long_pos h
  have l : 0<finish d s.front e := by unfold finish across;omega
  refine ⟨e,finish d s.front e,u.symm ▸ h,l,.inl (Nat.le_refl _),?_⟩
  rw [active,flash,u,endpoint _ p]
  exact ⟨(flag h m l (Nat.le_refl _)).mpr ⟨rfl,v⟩,k⟩

theorem shortOnly (g : Live O n s c) (h : Event (data p).length (device p) m s)
    (v : Read (data p).length s.front s.carry e) :
    0<e.short ∧ raw (e.out (data p).length) 0≠clear := by
  obtain ⟨_,t,l,y,j,f,a⟩ := h
  obtain rfl := v.unique l
  have k := g.front.clock
  rw [k] at v f
  have r : t≤finish (data p).length s.front e := by
    rcases j with h|⟨b,x,z,u,i,o⟩
    · exact h
    cases b
    · rw [g.slot,g.label,ForwardTandem.instruction] at i
      cases i
      rw [←elapsed v] at o
      omega
    by_cases b : finish (data p).length s.front e<t
    · have := stowed v u m b
      omega
    omega
  obtain ⟨rfl,q⟩ := (flag v m y r).mp f
  rw [endpoint _ (long_pos v)] at a
  exact ⟨q,a⟩

theorem silent (g : Live O n s c) (h : ¬halted c) (m : Mode) :
    ¬Event (data p).length (device p) m s := by
  intro u
  have a := g.front
  cases k : c.tape with
  | nil => exact h k
  | cons b w =>
    rw [k] at a
    obtain ⟨_,v,j,_⟩ := a.pop
    obtain ⟨l,f⟩ := shortOnly g u v
    cases b
    · exact f (zero a v)
    rw [a.clock] at v
    have := (one v j).1
    omega

end Rule30.ForwardWitness
