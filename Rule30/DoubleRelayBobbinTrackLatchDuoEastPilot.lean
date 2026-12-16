import Rule30.DoubleRelayBobbinTrackLatchDuoEastPacket

/-! Observe two sites strictly west of the original contact.
At every fourth retry the same sites in the moving frame recur.
They specify the orientation and time of a subsequent 0110, even
if the original contact itself has not been observed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Pilot
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Quiet.Beam (Packet)
set_option Elab.async false

variable (P v : Word)

def control (i : Nat) := west (row P v) (date P v i 0) (site P v i 0)

theorem pilot (i k : Nat) :
    west (row P v) (date P v i (4*k)) (site P v i (4*k))=control P v i := by
  let q := gate P v
  have a := q.decreasing (show 3*i+1<3*i+2 by omega)
  have b := q.decreasing (show 3*i+2<3*i+3 by omega)
  have c := q.decreasing (show 3*i+3<3*i+4 by omega)
  have f (m : Int) (h : m≤2) :
      run (row P v) (date P v i (4*k)) (site P v i (4*k)-m)=
        run (row P v) (date P v i 0) (site P v i 0-m) := by
    have z := q.periodic (opening P v i) (3*i+4) (7*k) (q.tap (3*i+1)-m) (by omega)
    have y := frame P v i 0
    simp only [Nat.mul_zero,Nat.add_zero] at y
    have e : 2^(3*i+4)*(7*k)=2^(3*i+2)*(7*(4*k)) := by
      rw [show 3*i+4=3*i+2+2 by omega,Nat.pow_add 2 (3*i+2) 2,Nat.mul_assoc]
      exact congrArg (Nat.mul _) (by omega)
    rw [e,←frame,←y,Ruler.frame,Ruler.frame] at z
    have eq (t : Int) : (gate P v).tap (3*i+1)+t-m=(gate P v).tap (3*i+1)-m+t := by omega
    rw [site,site,eq,eq]
    exact z
  exact Prod.ext (f 1 (by decide)) (f 2 (by decide))

theorem prior (i : Nat) {k : Nat} (u : 0<k) :
    date P v i 0<date P v i (4*k) ∧ site P v i 0<site P v i (4*k) :=
  (within P v i (show 0<4*k by omega)).symm

def signal (i k d : Nat) :=
  mark d (control P v i) (row P v) (date P v i (4*k)) (site P v i (4*k))

def instant (i k d : Nat) := date P v i (4*k)+skew d (control P v i)
def location (i k d : Nat) := site P v i (4*k)+↑(skew d (control P v i))

theorem origin (i k d : Nat) :
    signal P v i k d ↔
    Packet (row P v) (instant P v i k d) (location P v i k d) (vertical (control P v i)) := Iff.rfl

theorem residue (i k : Nat) :
    instant P v i k 7%7=tick P v i%7 := by
  have := mod7 P v i (4*k)
  unfold instant skew
  split <;> omega

theorem flare1001 (i k : Nat) :
    instant P v i k 1001%7=tick P v i%7 ∧
    (38+location P v i k 1001+39*↑(instant P v i k 1001))%143=flare P v i (4*k) := by
  have := mod7 P v i (4*k)
  unfold location instant flare skew
  split <;> omega

variable {P v} {H : Prop} {i d : Nat}

theorem reads (h : Emitter P v H) (k : Nat) (a : 2*d+6≤3*i+3) (u : d%2=1) :
    signal P v i k d ↔ samples P v true i=true :=
  exact (corridor h i (4*k)) a u (pilot P v i k)

theorem after16 (h : Emitter P v H) (g : samples P v true i=true) : 16≤i := by
  have d : v≠[] := fun e => h.ongoing 0 ((Weave.empty v).mpr e)
  obtain ⟨b,w,rfl⟩ := List.exists_cons_of_ne_nil d
  have x : expanded P (b::w) 0=Z 16++(Weave.letter b++tape w) := by
    change tape (b::w)=_
    rw [encode,List.flatMap_cons,←encode,List.append_assoc]
  apply Nat.le_of_not_gt
  intro u
  rw [actual h] at g
  have := Span.silent (p:=program P) (w:=tape (b::w)) x (Nat.zero_le i) (by omega : i<0+16)
  rw [this] at g
  contradiction

theorem all (h : Emitter P v H) (i k : Nat) :
    16≤i ∧ signal P v i k 7 ↔ samples P v true i=true := by
  constructor
  · rintro ⟨u,g⟩
    exact (reads h k (by omega) (by decide)).mp g
  intro g
  have u := after16 h g
  exact ⟨u,(reads h k (by omega) (by decide)).mpr g⟩

theorem long (h : Emitter P v H) (k : Nat) (a : 669≤i) :
    signal P v i k 1001 ↔ samples P v true i=true :=
  reads h k (by omega) (by decide)

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.East.Pilot
