import Rule30.DoubleRelayBobbinScript
import Rule30.DoubleRelayBobbinScriptDeck
import Rule30.DoubleRelayBobbinTrackTwinSource
import Rule30.DoubleRelayBobbinTrackInputCost

/-! One fixed eight-phase table with the entire source program on
a rewindable script. The controller alphabet is independent of all
source labels, counter values and durations. -/
namespace Rule30.DoubleRelay.Bobbin.Script
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def alphabet := Deck.symbols code label inverse
def machine := Deck.controller program
def payload := alphabet.program machine
def source : CTS.Program := Track.Shape.table payload
def encoding := Rotor.Front.Pair.Compass.Queue.code source
def report := Weave.QueueRun.report (Track.machine payload)

theorem letters : alphabet.n=486 := rfl

theorem base : alphabet.B=4096 := by
  rw [Track.Alphabet.B,Track.Alphabet.h,letters]
  have h : Nat.log2 (3*486+2) = 10 := by
    have a : 10 ≤ Nat.log2 (3*486+2) := (Nat.le_log2 (by decide)).mpr (by decide)
    have b : Nat.log2 (3*486+2) < 11 := (Nat.log2_lt (by decide)).mpr (by decide)
    omega
  rw [h]

theorem eight : source.size=8 := rfl

theorem rules : List.ofFn source.rules=Track.Shape.appendants payload := rfl

theorem payloadBound : payload.length≤16106323968 := by
  have h := alphabet.capacity_tight machine (r:=2) (fun b x => Deck.small program x b)
  rw [base] at h
  rw [payload,Track.Alphabet.program_length,Track.Alphabet.size,base]
  exact Nat.mul_le_mul_left _ h

theorem sourceBound : ((List.ofFn source.rules).map List.length).sum≤128850591800 := by
  rw [rules,Track.Shape.total]
  have := payloadBound
  omega

theorem blank : encoding.left.bits=[false] ∧ encoding.right.bits=[false] := ⟨rfl,rfl⟩

variable {m : Nat} (p : Table m) (s : State m)

def cells := Deck.input (initial p s)
def word := alphabet.input machine (cells p s)
def input := Weave.input (word p s)
def board := encoding.row (input p s)

theorem width :
    (cells p s).length = 2*(2^s.x+2^s.y+2^s.pc.val+(tape p).length)+1 :=
  Deck.length_input (initial p s)

theorem inputBound :
    (input p s).length≤128851247104*(2*(2^s.x+2^s.y+2^s.pc.val+m*(2*m+5))+2) := by
  have h := alphabet.literal_bound machine (cells p s)
  have l : alphabet.size machine≤16106323968 := by
    have u := payloadBound
    rwa [payload,Track.Alphabet.program_length] at u
  rw [width,base,Nat.mul_comm _ (alphabet.size machine+20*4096),← Nat.mul_assoc] at h
  apply Nat.le_trans h
  exact Nat.mul_le_mul (by omega) (by have := tape_length p;omega)

theorem fixed :
    Halts CTS.next CTS.halted (CTS.initial source (input p s)) ↔
      Halts (Two.step p) (Two.stopped p) s := by
  obtain ⟨safe,h⟩ := Deck.correct program (initial p s)
  exact (alphabet.correct machine (Deck.nonempty program) (Deck.present (initial p s)) safe).trans
    (h.trans (correct p s))

theorem moving :
    report (board p s) ↔ Halts (Two.step p) (Two.stopped p) s :=
  (Weave.QueueRun.decoded _ _).trans (fixed p s)

end Rule30.DoubleRelay.Bobbin.Script
