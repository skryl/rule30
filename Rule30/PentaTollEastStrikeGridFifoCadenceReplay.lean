import Rule30.PentaTollEastStrikeGridFifoCadencePairRoute

/-! Why the date chain still has to be anchored. On every Cadence
board, alternative starts pass every local moving-band parser and
obey every local appendant time. Even an infinite forty-command
train of simultaneous high pairs can be obtained from a wrong start.
No perturbation of the row is involved. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Quarter.Replay
open DoubleRelay.Bobbin.Track
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open TrackChime.Cycle (Board)
open TrackTriplet (rest)
open ForwardLoom.Spur
set_option Elab.async false
set_option maxHeartbeats 1700000
set_option maxRecDepth 950

variable {P w : Word} {H : Prop} (a : Board P w) {o j : Nat} {v u : Word} {b : Bool}

def date (P v : Word) (o j : Nat) := Queue.launch (3*(o+j)) (rest P v j)
def tick (v : Word) (o j : Nat) :=
  a.device.P*(date P v o j+offset a.device (o+j))
def bit (v : Word) (o j d : Nat) :=
  run a.x (tick a v o j) (a.device.tap (3*(o+j)+d)+↑(tick a v o j))
def high (v : Word) (o j : Nat) :=
  (o+j)%8=0 ∧ bit a v o j 1=true ∧ bit a v o j 26=true

theorem parsed (v : Word) (o j r : Nat) (z : Word) :
    a.device.parse (a.device.row (date P v o j)) r z=true ↔
      r=3*(o+j) ∧ z=rest P v j := by
  apply a.device.parsed
  exact Nat.zero_add _

theorem reads (v : Word) (o j : Nat) :
    bit a v o j 1=(rest P v j).headD false :=
  Quarter.head a.device (o+j) _

theorem command (p : o%8=0) (s : rest P v j=b::u) :
    date P v o j+Queue.cost (Latch.table P) (3*(o+j)) b u=date P v o (j+1) := by
  have g := Walker.symbols (Latch.table P) (TrackTriplet.init v) j b u s
  change rest P v (j+1)=_ at g
  have e : Queue.phase (Latch.table P) (3*(o+j))=Queue.phase (Latch.table P) (3*j) := by
    apply Fin.ext
    change 3*(o+j)/3%8=3*j/3%8
    omega
  rw [date,s,(Queue.crossed ..).2,date,g,←Nat.add_assoc,Nat.mul_succ 3 (o+j),
    Queue.production,Queue.production,e]

theorem step (p : o%8=0) (s : rest P v j≠[]) :
    ∃u, a.device.parse (a.device.row (date P v o j)) (3*(o+j)) (bit a v o j 1::u)=true ∧
      date P v o j+Queue.cost (Latch.table P) (3*(o+j)) (bit a v o j 1) u=
        date P v o (j+1) := by
  obtain ⟨b,u,e⟩ := List.exists_cons_of_ne_nil s
  refine ⟨u,?_⟩
  rw [parsed,reads,e,List.headD_cons]
  exact ⟨⟨rfl,rfl⟩,command p e⟩

theorem late (cut : Nat) (v : Word) (j : Nat) :
    cut<a.device.P*date P v (8*(cut+1)) j := by
  rw [date,Queue.formula]
  refine Nat.lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_left _ a.device.positive)
  refine Nat.lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact Nat.lt_of_le_of_lt (by omega : cut≤3*(8*(cut+1)+j)) Nat.lt_two_pow_self

theorem echo (p : o%8=0) (j : Nat) : high a [false] o j ↔ j%40=0 := by
  rw [high,reads]
  constructor
  · rintro ⟨g,b,_⟩
    have d : High (Latch.seed P) j := (TrackTriplet.high P [false] j).mp b
    rw [Latch.high_iff] at d
    omega
  intro z
  have m : rest P [false] j=marker := by
    change (iterateSource CTS.next (Latch.seed P) j).tape=marker
    rw [←Nat.div_add_mod j 40,z,Nat.add_zero,Latch.cycle]
    rfl
  refine ⟨by omega,by rw [m];rfl,?_⟩
  change a.device.row (date P [false] o j+offset a.device (o+j)) (a.device.tap (3*(o+j)+26))=true
  rw [date,m,start]

theorem unanchored (cut : Nat) :
    ∃o, o%8=0 ∧ ∀j,
      cut<a.device.P*date P [false] o j ∧
      (∃u, a.device.parse (a.device.row (date P [false] o j)) (3*(o+j))
            (bit a [false] o j 1::u)=true ∧
        date P [false] o j+Queue.cost (Latch.table P) (3*(o+j)) (bit a [false] o j 1) u=
          date P [false] o (j+1)) ∧
      (high a [false] o j ↔ j%40=0) := by
  refine ⟨8*(cut+1),by omega,fun j =>
    ⟨late a cut [false] j,step a (by omega) ?_,echo a (by omega) j⟩⟩
  exact DoubleRelay.Bobbin.Track.Latch.forever P (false,[false]) (by simp) j

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Quarter.Replay
