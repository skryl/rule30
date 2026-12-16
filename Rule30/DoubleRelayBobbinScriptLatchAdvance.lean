import Rule30.DoubleRelayBobbinTrackCompiler
import Rule30.DoubleRelayBobbinScriptLatchBlock

/-! Legal controller transitions give actual positive command intervals in the same unmodified cyclic-tag computation. The endpoint and reader equality hold for every previously accumulated pulse count. -/
namespace Rule30.DoubleRelay.Bobbin.Script.Latch
open Track (Kind Controller Ready kind count sweep entry)
open Weave.Counter (Safe Move)
open Deck (Cell Item)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {Q : Type} {p : Program Q} {w : List (Cell Q)}

open Track (Alphabet machine Lane Select)
open Weave (Machine clock)

variable (a : Alphabet (Cell Q)) {u : Word}

theorem alignment (g : Good p w) :
    let r := rank a.h (long p w)
    (entry (controller p) w).stride a.B=2^(r+2) ∧
    (entry (controller p) w).offset a.B=2^(r+1) := by
  have small : Lane.even.stride a.B=2^(a.h+2+2) ∧
      Lane.even.offset a.B=2^(a.h+2+1) := by
    rw [Lane.stride,Lane.offset,Alphabet.B,show a.h+2+2=a.h+1+3 by omega,
      show a.h+2+1=a.h+1+2 by omega,Nat.pow_add 2 (a.h+1) 3,Nat.pow_add 2 (a.h+1) 2]
    exact ⟨Nat.mul_comm _ _,Nat.mul_comm _ _⟩
  have big : Lane.before.stride a.B=2^(a.h+3+2) ∧
      Lane.before.offset a.B=2^(a.h+3+1) := by
    rw [Lane.stride,Lane.offset,Alphabet.B,show a.h+3+2=a.h+1+4 by omega,
      show a.h+3+1=a.h+1+3 by omega,Nat.pow_add 2 (a.h+1) 4,Nat.pow_add 2 (a.h+1) 3]
    exact ⟨Nat.mul_comm _ _,Nat.mul_comm _ _⟩
  unfold long entry
  cases e : kind (controller p) w
  · exact False.elim (live g e)
  · exact small
  · exact small
  cases w.any (controller p).flag
  · exact small
  exact big

theorem select (g : Good p w) (r : a.Represents (controller p) w u) :
    let k := rank a.h (long p w)
    u.length%2^(k+2)=2^k ∧ a.Represents (controller p)
      (Track.step (controller p) w) (Select (a.program (controller p)) u k) := by
  obtain ⟨v,e,rfl⟩ := r
  obtain ⟨t,f,s⟩ := Track.trace (controller p) (a.extra (controller p))
    (nonempty _) (ready g) e
  obtain ⟨m,z⟩ := alignment a g
  have d := a.end_offset _ f
  rw [m,z] at d
  refine ⟨Track.finish_mod d,?_⟩
  have y : Select (a.program (controller p)) (a.raw (controller p) v)
        (rank a.h (long p w)) =
      (a.scan (controller p) (entry (controller p) w) v).flatMap
        (Track.emit (a.program (controller p))) := by
    rw [Select,Alphabet.scan,m,z]
  rw [y,a.scan_live _ f ((Track.entry_live _ _).mpr (live g)),Alphabet.restore]
  exact ⟨_,s (live g),rfl⟩

theorem progress (g : Good p w) (r : a.Represents (controller p) w u) :
    let P := a.program (controller p)
    ∃ j v, 0<j ∧ a.Represents (controller p) (Track.step (controller p) w) v ∧
      iterateSource CTS.next (sourceAt P u) j=sourceAt P v ∧
      ∀b k, watch a.h (sourceAt P u) (false,⟨0,b,k⟩) j=scored b (long p w) k := by
  let P := a.program (controller p)
  let d := rank a.h (long p w)
  have z := (select a g r)
  refine ⟨clock (machine P).compile (false,u) (d+2),_,?_,z.2,?_,?_⟩
  · have l := List.length_pos_iff.mpr (a.nonempty _ r)
    rw [Track.Timing.clock_succ,Weave.cost]
    dsimp only
    omega
  · rw [sourceAt,Machine.reached,Track.selected P u d z.1];rfl
  intro b k
  have pos : 0<(a.program (controller p)).length := by
    rw [Alphabet.program_length];exact a.size_pos _
  exact score a.h P u (List.length_pos_iff.mp pos) b (long p w) k z.1

end Rule30.DoubleRelay.Bobbin.Script.Latch
