import Rule30.TrackBeaconStripe

/-! Positive counts place the same seam in one of ten contiguous
positions of a fixed 22-cell window. -/
namespace Rule30.TrackBeacon.Line
open HiddenTile Pace
open Ruler (frame)
set_option Elab.async false

variable {w : Bits} {k : Nat} {x : Row} {j : Int}

def Seen (x : Row) := ∃t,fires (run x t)

theorem reaches (g : w.count true<k) : Seen (board k w) := by
  let r := 17*(k-1-w.count true)/10
  let m := reserve w.length k-r
  have eq : reserve w.length k+1=m+(r+1) := by unfold m r reserve;omega
  have h := pulse k w
  rw [eq,Balance.blanks,←Balance.concat] at h
  rw [show List.replicate m Piece.middle=Balance.blanks m from rfl] at h
  have a := h.travel.word
  rw [←Ruler.add,(Balance.plain m).1,(Balance.plain m).2.1] at a
  have l : port w.length k≤edge w.length k-↑(78*m:Nat) := by unfold edge;omega
  have q : Strip (frame (board k w) (start w+68*m))
      (edge w.length k-↑(78*m:Nat)) 13 mark := by
    intro i e
    rw [upper _ _ _ _ (by omega)]
    exact a i e
  exact ⟨_,receipt q (by unfold edge port start cutoff m r at *;omega)
    (by unfold edge port start cutoff m r at *;omega)⟩

theorem threshold (k : Nat) (w : Bits) : Seen (board k w) ↔ w.count true<k := by
  constructor
  · rintro ⟨t,h⟩
    exact Nat.lt_of_not_ge fun a => silent a t h
  exact reaches

theorem turnover (w : Bits) (k : Nat) (t : Nat) (h : fires (run (board k w) t)) :
    start w≤t := Nat.le_of_not_lt fun e => premature k e h

end Rule30.TrackBeacon.Line
