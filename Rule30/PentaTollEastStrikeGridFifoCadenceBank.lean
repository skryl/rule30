import Rule30.PentaTollEastStrikeGridFifoCadenceHandoff
import Rule30.DoubleRelayBobbinTrackLatchEdgeCore
import Rule30.TrackLyricWait

/-! Erasing lanes contribute no high bits. For any initial array
with the universal selector scale, the stage padding is confined
to three values. The universal controller realizes only two. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Startup
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Track (Lane Alphabet Sym Z)
open Track.Latch (enlarge bank)
open scoped List
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1300

variable {α : Type} (a : Alphabet α) (c : Track.Controller α)

theorem blank (l : Lane) (s : Track.Latch.Symbol α) (g : Track.live l=false) (j : Nat) :
    ((Track.Latch.layout a c).data l s)[j]?.getD false=false := by
  have v : (Track.Latch.layout a c).data l s=Z ((enlarge a).room c l) := by
    cases s with
    | inl b => exact if_neg (show ¬Track.live l=true by rw [g];decide)
    | inr b => exact if_neg (show ¬Track.live l=true by rw [g];decide)
  rw [v,Z,List.getElem?_replicate]
  split <;> rfl

theorem width (m : Nat) (s : Sym α) : Track.width c (8*m) s%4=0 := by
  cases s with
  | cell b x =>
    rw [Track.width]
    apply (show ∀d : Nat,d%4=0 → (16*(8*m)+d)%4=0 by intro d g;omega)
    have f : (8*m/2)%4=0 := by omega
    have t : (4*(8*m))%4=0 := by omega
    have g : (2*(8*m))%4=0 := by omega
    cases c.kind x <;> cases c.flag x <;> cases b <;>
      first | rfl | exact f | exact t | exact g
  | _ => rw [Track.width] <;> omega

theorem body (size : (enlarge a).B=2097152) (u : List (Sym α)) :
    (Track.Latch.body a c u).length%4=0 := by
  unfold Track.Latch.body
  induction u with
  | nil => rfl
  | cons s u ih =>
    rw [Alphabet.tape_cons,List.length_append,Alphabet.block_length,
      Track.Latch.bank_length,Alphabet.size,size]
    have g : Track.width c 2097152 s%4=0 := width c 262144 s
    omega

theorem padding (size : (enlarge a).B=2097152) (v : List α) :
    let m := TrackUniform.pad (Track.Latch.input a c v)
    m=2 ∨ m=6 ∨ m=10 := by
  dsimp only [TrackUniform.pad,Track.Latch.input,Track.Latch.framed,Track.Latch.panel]
  rw [List.length_append,List.length_append,Track.Latch.head_length_bank,
    Track.Latch.bank_length,Alphabet.size,size]
  have d := body a c size (Track.mark true v++[.last])
  have e : (Track.Latch.rim a c []).length=0 := rfl
  omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Startup
