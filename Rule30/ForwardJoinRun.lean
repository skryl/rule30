import Rule30.ForwardJoinRead

/-!
Before empty the moving front never reaches the marker. On empty
there are two possibilities. The tentative zero already puts the
two pairs on the same sites, or the next search brings them there.
-/
namespace Rule30.ForwardJoin
open Rotor.Front.Pair.Compass
open Queue (data)
open CTS (Program Config halted)
open ForwardBounce (level depth)
open ForwardRhythm (State Read Command Live Track)
open ForwardSlice (Device device)
open ForwardTandem (item)

def Event (d : Nat) (D : Device) (s : State) :=
  ∃ e, Read d s.front s.carry e ∧ (Scan d s.front e s.marker.port.pose.lag ∨
    ∃ b, e.bit=some b ∧ During d (item D s.slot b) (e.out d) s.marker)

inductive Reports (d : Nat) (D : Device) : State → Prop
  | hear {s} : Event d D s → Reports d D s
  | follow {s t} : Command d D s t → Reports d D t → Reports d D s

variable {p : Program} {O n : Nat} {s : State} {c : Config p} {e : ForwardRhythm.Hit}

theorem gap (f : Live O n s c) (h : ¬halted c)
    (v : Read (data p).length s.front s.carry e) :
    e.port.pose.lag<s.marker.port.pose.lag := by
  have a := f.front
  have t := f.edge.placed.delay
  cases l : c.tape with
  | nil => exact False.elim (h l)
  | cons b w =>
    rw [l] at a t
    obtain ⟨_,u,_,_,k,_⟩ := a.pop
    obtain rfl := v.unique u
    have j : depth n (b::w)+2≤level n (b::w)+2 := by
      unfold depth level Queue.limit
      rw [List.length_cons]
      split <;> omega
    rw [t]
    exact ForwardWitness.gap k j

theorem silent (f : Live O n s c) (h : ¬halted c) : ¬Event (data p).length (device p) s := by
  rintro ⟨e,v,k⟩
  have t := gap f h v
  rcases k with l|⟨_,_,l⟩
  · exact early t l
  exact During.separate (x:=e.out (data p).length) t l

theorem final (f : Live O n s c) (h : halted c) :
    Reports (data p).length (device p) s := by
  have a := f.front
  have t := f.edge
  rw [h] at a t
  obtain ⟨e,v,k,_,l,j⟩ := a.drain
  by_cases u : e.port.pose.lag=s.marker.port.pose.lag
  · refine .hear ⟨e,v,.inl ?_⟩
    rw [a.clock] at v
    exact scan v l u
  obtain ⟨y,q,_,_,_,m,_⟩ := j.stop
  let d := (data p).length
  let b : State := ⟨e.out d,e.clock,s.marker,(s.slot+1)%p.size⟩
  have i := (ForwardBeat.meeting t j q).2.1
  refine .follow (t:=b) ⟨e,false,v,k,?_,rfl,rfl⟩ (.hear ⟨y,q,.inl ?_⟩)
  · rw [f.slot,f.label,ForwardTandem.instruction]
    exact .done
  rw [j.clock] at q
  exact scan q m i

end Rule30.ForwardJoin
