import Rule30.PentaTollEastStrikeGridFifoCadenceFirst
import Rule30.TrackLyricHalf
import Rule30.DoubleRelayBobbinTrackLatchCost
import Rule30.DoubleRelayBobbinTrackBinaryExact
import Rule30.DoubleRelayBobbinTrackFixedVolume

/-! The unmodified universal interpreter takes just two padding lengths.
The width of its initial array is a power of two. That excludes the third
otherwise admissible length, which produces a spurious early pickup. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Startup
open DoubleRelay.Bobbin
open Track.Latch (enlarge bank)
open Track.Latch.Fixed (alphabet cells word)
open Weave.Counter (level)
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 1300

theorem capacity : alphabet.capacity Track.Latch.Fixed.controller=50*2097152+3 := by
  have h : Universal.program Universal.entry≠.halt :=
    Universal.active (fun _ : Fin 1 => .halt) ⟨0,0,0⟩
  have j : Weave.Counter.stopping Universal.program Universal.entry=false := by
    rw [Weave.Counter.stopping]
    cases e : Universal.program Universal.entry <;> first | rfl | contradiction
  rw [alphabet,Track.Latch.Fixed.controller,Track.Binary.capacity_exact Universal.program _ j,Track.Fixed.base]

theorem exactStride :
    TrackLyric.Half.stride alphabet Track.Latch.Fixed.controller=16*2097152*(50*2097152+3)+16*2097152 := by
  have s : alphabet.B=2097152 := Track.Fixed.base
  have q : (enlarge alphabet).B=alphabet.B := TrackLyric.Sender.magnitude.trans s.symm
  rw [TrackLyric.Half.stride,Track.Latch.bank_length,Track.Latch.unchanged _ _ q,
    Track.Alphabet.size,q,s,capacity]

theorem trits (k : Nat) : 2^(k+1)%3=if k%2=0 then 2 else 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]
    split <;> split <;> first | rfl | omega

theorem residue (k : Nat) :
    let r := (2^(k+1)+2)*(16*2097152*(50*2097152+3)+16*2097152)+2*2097152
    (22-r%12)%12=if k%2=0 then 2 else 6 := by
  have t := trits k
  dsimp only
  split at t <;> split <;> omega

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem localStart : ∀x∈cells p s,Track.Latch.Fixed.controller.kind x=.localStep := by
  intro x h
  rw [cells,Weave.Counter.Small.input,Weave.Counter.compact,Weave.Counter.encode,
    Weave.Counter.pack] at h
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact TrackLyric.Half.running _ _ _ _

theorem parity :
    pad p s=if level (Universal.initial p s)%2=0 then 2 else 6 := by
  have z : (cells p s).length=2^(level (Universal.initial p s)+1) := by
    rw [cells,Weave.Counter.Small.input,List.length_map,Weave.Counter.compact,Weave.Counter.length]
    rfl
  rw [pad,TrackUniform.pad,word,TrackLyric.Half.full _ _ _ (localStart p s),
    z,exactStride,TrackLyric.Sender.magnitude]
  exact residue _

theorem either : pad p s=2 ∨ pad p s=6 := by
  rw [parity]
  split <;> simp

/-- Two external finite Rule 30 checks, kept separate from the kernel reduction. -/
def sample : Prop := pickup (control 2) 5=false ∧ pickup (control 6) 5=false

theorem quiet (h : sample) (t : Nat) (l : t<11079585) :
    ¬Plate.alarm.fires (run (Probe.fixedBoard p s).x t) := by
  rcases either p s with e|e
  · exact before p s 2 h.1 e t l
  exact before p s 6 h.2 e t l

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Startup
