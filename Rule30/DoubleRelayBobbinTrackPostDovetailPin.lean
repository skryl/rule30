import Rule30.DoubleRelayBobbinTrackPostDovetail

/-! A small common-west diagnostic. The receiver for every choice of the far eastern bit and all later eastern material is identical. The bit forms the left-moving front and enters the same courier gate after an arbitrary delay. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open Resume (Record)
open ForwardLoom.Spur (heads)
set_option Elab.async false

namespace Pin
variable (t k n : Nat)

def site := Post.here k+↑t

def packet (b : Bool) (east : Row) : Row := fun j =>
  if j<site t k then false else if j=site t k then b else east j

def board (b : Bool) (east : Row) := Mask.row (packet t k b east) t k true

def ticket : Record := ⟨0,t,k,n⟩

theorem early (b : Bool) (x : Row) (u : Nat) (j : Int) (l : j+↑u<site t k) :
    run (packet t k b x) u j=false := by
  induction u generalizing j with
  | zero => exact if_pos (by omega)
  | succ u ih =>
    rw [run,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]
    rfl

theorem armed (b : Bool) (x : Row) : run (packet t k b x) t (here k)=b := by
  have a (i : Nat) (l : i≤t) :
      run (packet t k b x) i (site t k-↑i)=b := by
    induction i with
    | zero => simp [run,packet]
    | succ i ih =>
      rw [run,Rule30.step,early _ _ _ _ _ _ (by omega),early _ _ _ _ _ _ (by omega),
        show site t k-↑(i+1:Nat)+1=site t k-↑i by omega,ih (by omega)]
      cases b <;> rfl
  simpa [site] using a t (Nat.le_refl _)

theorem pins_low (b : Bool) (x : Row) (i : Fin t) :
    Post.pins (packet t k b x) t k i=(false,false) := by
  have l := i.isLt
  rw [Post.pins,early _ _ _ _ _ _ (by unfold start site;omega),
    early _ _ _ _ _ _ (by unfold start site;omega)]

theorem fixed (b c : Bool) (x y : Row) (i : Int) (l : i<site t k) :
    board t k b x i=board t k c y i := by
  by_cases e : i<start t k
  · exact Mask.common _ _ _ _ _
      (funext fun j => (pins_low t k b x j).trans (pins_low t k c y j).symm) i e
  simp [board,Mask.row,e,packet,l]

theorem contact (b : Bool) (x : Row) :
    board t k b x (site t k)=b := by
  rw [board,Mask.row,if_neg (by unfold start site;omega),packet,if_neg (by omega),if_pos rfl]

theorem single (x : Row) (i : Int) :
    board t k true x i≠board t k false x i ↔ i=site t k := by
  by_cases l : i<site t k
  · rw [fixed t k true false x x i l]
    simp [Int.ne_of_lt l]
  by_cases e : i=site t k
  · rw [e,contact,contact]
    simp
  simp [board,Mask.row,show ¬i<start t k by unfold start;unfold site at l;omega,packet,e]

theorem heard (l : 0<k) (b : Bool) (x : Row) :
    (ticket t k n).seen (board t k b x) true b := by
  let y := packet t k b x
  have r := Mask.ready y t k true
  have q := Mask.toggle y t k true
  have u := Mask.invert y t k true
  have e : run y t (here k)=b := armed t k b x
  rw [e] at r q u
  refine ⟨(Mask.raw y t k true).trans e,Mask.flag ..,?_,
    ⟨Mask.crossed q l,fun j _ => Mask.reported q l j⟩,
    ⟨Mask.crossed u l,fun j _ => Mask.reported u l j⟩⟩
  constructor
  · rw [Record.receipt,run_add]
    exact Mask.crossed r l
  intro j _
  rw [Record.receipt,Nat.add_assoc,Nat.add_assoc,Fast.marker,TagRelay.Apex.Beacon.shift,
    ←Nat.add_assoc _ 482 j]
  exact Mask.reported r l j

end Pin

end Rule30.DoubleRelay.Bobbin.Track.Post.Dovetail
