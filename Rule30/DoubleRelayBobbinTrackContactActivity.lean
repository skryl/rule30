import Rule30.DoubleRelayBobbinTrackContact
import Rule30.DoubleRelayBobbinTrackRecurs

/-! Single-site reads at the openings of the moving Queue observer.
The previous restarts are required. The sample uses the real row at
a computable space-time coordinate and does not inspect the source. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Contact
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def date (d : Nat) (x : Row) (n t : Nat) :=
  t+(Queue.board d x).P*2^(3*n)

def site (d : Nat) (x : Row) (n t : Nat) : Int :=
  (Queue.board d x).tap (3*n+1)+↑(date d x n t)

def Pulse (size d : Nat) (x : Row) (i n t : Nat) :=
  Open size d x n t ∧ n%size=i ∧ run x (date d x n t) (site d x n t)=false

def Recurrent (size d : Nat) (x : Row) (i : Nat) :=
  ∀m,∃n t,m≤n ∧ Pulse size d x i n t

variable {p : CTS.Program} {w : Word} {n i t : Nat}
local notation "C" => CTS.initial p w
local notation "X" => Encoding.row (Queue.code p) w
local notation "D" => List.length (Queue.data p)

theorem Open.pulse (o : Open p.size D X n t) :
    Pulse p.size D X i n t ↔ Fires C i n := by
  rw [Pulse,and_iff_right o,Fires,Active,o.phase,←o.raw]
  unfold site date
  rw [(Queue.fixedClock (Queue.ready p w)).1]
  rfl

theorem Open.before (o : Open p.size D X n t) : n<date D X n t := by
  have d : 0<(Queue.board D X).P := (Queue.board D X).e.positive (Queue.board D X).i
  exact Nat.lt_of_le_of_lt o.long (Nat.lt_add_of_pos_right (Nat.mul_pos d (Nat.two_pow_pos _)))

theorem pulse : (∃t,Pulse p.size D X i n t) ↔ Fires C i n := by
  constructor
  · rintro ⟨t,g⟩
    exact g.1.pulse.mp g
  intro h
  have l : ¬CTS.halted (iterateSource CTS.next C n) := by
    intro d
    have b := h.2
    rw [show (iterateSource CTS.next C n).tape=[] from d] at b
    contradiction
  obtain ⟨t,o⟩ := opens l
  exact ⟨t,o.pulse.mpr h⟩

theorem recurrent : Recurrent p.size D X i ↔ Recurs C i := by
  constructor
  · intro h m
    obtain ⟨n,t,e,r⟩ := h m
    exact ⟨n,e,pulse.mp ⟨t,r⟩⟩
  intro h m
  obtain ⟨n,e,r⟩ := h m
  obtain ⟨t,u⟩ := pulse.mpr r
  exact ⟨n,t,e,u⟩

theorem Recurrent.late (h : Recurrent p.size D X i) (m : Nat) :
    ∃n t,m<date D X n t ∧ Pulse p.size D X i n t := by
  obtain ⟨n,t,e,r⟩ := h m
  exact ⟨n,t,Nat.lt_of_le_of_lt e r.1.before,r⟩

end Rule30.DoubleRelay.Bobbin.Track.Contact

namespace Rule30.DoubleRelay.Bobbin.Track.Fixed
open Rotor.Front.Pair.Compass
set_option Elab.async false
variable {m : Nat} (p : Fin m → Two.Instr (Fin m)) (s : Two.Config (Fin m))

theorem recurrent {j : Nat} (h : j<8) :
    Contact.Recurrent 8 (Queue.data source).length (encoding.row (input p s)) j ↔
      ¬Halts (Two.step p) (Two.stopped p) s :=
  (Contact.recurrent (p:=source) (w:=input p s)).trans (recurs p s h)

end Rule30.DoubleRelay.Bobbin.Track.Fixed
