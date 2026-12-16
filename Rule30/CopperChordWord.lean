import Rule30.CopperChordClock

/-! Adding a single false cell changes the selected residue. The ordinary selector then loses its sole high and converges to the singleton. Without the append it enters the live five-letter cycle. -/
namespace Rule30.Copper.Chord
open DoubleRelay.Bobbin
open MovingReel
open CyclicScan hiding first
open HiddenTile.Ivy.Fifo (Word)
open Carillon (Stream Token)
open Ruler (frame)
open Carillon.Token
open Coda (Same)
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock)
open Flare.Focus.Path (state live)
open Binary (age elapsed)
open Diagonal.Packets.Spatial (Determined)


set_option Elab.async false
open Track.Latch.Pair (payload)
variable (h : Nat)

def D := 2^(h+2)
def block : Word := List.ofFn fun i : Fin (D h*5) => decide (i.val=D h*2)
def input (b : Bool) := if b then block h++[false] else block h

theorem widthAt : (block h).length=D h*5 := List.length_ofFn
theorem pos : 0<D h := Nat.two_pow_pos _

theorem present (b : Bool) : input h b≠[] := by
  have := pos h
  apply List.length_pos_iff.mp
  cases b <;> simp [input,widthAt] <;> omega

theorem sampled : Track.pick (D h) 0 (block h)=Track.Latch.Pair.word true := by
  apply List.ext_getElem?
  intro i
  rw [Track.pick_at_of_pos (pos h),Nat.add_zero,block,List.getElem?_ofFn]
  by_cases a : i<5
  · rw [dif_pos (Nat.mul_lt_mul_of_pos_left a (pos h))]
    have y : decide (D h*i=D h*2)=decide (i=2) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨Nat.eq_of_mul_eq_mul_left (pos h),congrArg _⟩
    change some (decide (D h*i=D h*2))=_
    rw [y]
    obtain rfl|rfl|rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    all_goals decide
  rw [dif_neg (Nat.not_lt.mpr (Nat.mul_le_mul_left _ (Nat.le_of_not_gt a))),
    List.getElem?_eq_none (show (Track.Latch.Pair.word true).length≤i from Nat.le_of_not_gt a)]

theorem dropped : Track.pick 4 2 (input h true)=List.replicate (D h*5/4) false := by
  have v : D h=2^h*4 := (Track.quarters h).1
  apply List.ext_getElem?
  intro i
  rw [Track.pick_at_of_pos (by decide : 0<4),List.getElem?_replicate]
  by_cases a : i<D h*5/4
  · rw [if_pos a,input,if_pos rfl,List.getElem?_append_left (by rw [widthAt];omega),
      block,List.getElem?_ofFn,dif_pos (by omega)]
    change some (decide (4*i+2=D h*2))=some false
    rw [decide_eq_false (show ¬4*i+2=D h*2 by omega)]
  rw [if_neg a,List.getElem?_eq_none (by simp [input,widthAt];omega)]

theorem wide (i : Nat) :
    2≤((Track.Latch.machine payload).state (false,input h false) i).2.length := by
  change 2≤((Track.Latch.machine payload).state (false,block h) i).2.length
  by_cases g : i<h+2
  · apply Nat.le_of_not_gt
    intro z
    have p := Track.Latch.wide payload (false,block h) i
    have e := Nat.le_trans p (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ z))
    rw [Nat.mul_one] at e
    change (block h).length≤2^i at e
    rw [widthAt,D] at e
    have := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt g)
    have := Nat.two_pow_pos (h+2)
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt g)
  rw [Weave.Machine.advance,(Track.Latch.Silence.selected_at payload _ (h+2) 5 (widthAt h)).1,
    ←show D h=2^(h+2) from rfl,sampled]
  exact Track.Latch.Pair.wide _

theorem narrow :
    ∃k,(Track.Latch.machine payload).state (false,input h true) k=(false,[false]) := by
  have v : D h=2^h*4 := (Track.quarters h).1
  have z : (input h true).length%2^(0+2)=2^0 := by
    simp [input,widthAt];omega
  have e := Track.Latch.selected payload _ 0 z
  rw [Track.Select,show 2^(0+2:Nat)=4 from rfl,show 2^(0+1:Nat)=2 from rfl,dropped,
    Track.emit_zeros] at e
  obtain ⟨k,u⟩ := Track.Latch.converge payload false (D h*5/4+1) (by omega)
  rw [Track.Z,List.replicate_succ] at u
  exact ⟨2+k,by rw [Weave.Machine.advance,e];exact u⟩

end Rule30.Copper.Chord
