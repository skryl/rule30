import Rule30.BobbinRelayRailTwentyThreeParallelFieldRead

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Two independent streams of literal fields. Every command remains
raw until the preceding command finishes. Arbitrary inputs are
allowed. Eventually periodic operands require only eventual periods
in the physical row.
-/

namespace Field
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

abbrev Bits := Nat → Bool

def empty : Tape := fun _ => false
def feed (a b : Bits) (j : Nat) : Tape := fun i =>
  prefixTape (record (a (j+i/660)) (b (j+i/660))) empty (i%660)

theorem early (w : List Bool) (s t : Tape) (i : Nat) (h : i<width w) :
    prefixTape w s i=prefixTape w t i := by
  induction w generalizing i with
  | nil => simp [width] at h
  | cons b w ih =>
    rw [width] at h
    rw [prefixTape,prefixTape,Rec.concat,Rec.concat]
    split
    · rfl
    exact ih _ (by omega)

theorem late (w : List Bool) (s : Tape) (i : Nat) :
    prefixTape w s (width w+i)=s i := by
  induction w with
  | nil => simp [prefixTape,width]
  | cons b w ih =>
    rw [width,prefixTape,Rec.concat,if_neg (by omega),
      show extent b+width w+i-extent b=width w+i by omega]
    exact ih

theorem expose (a b : Bits) (j : Nat) :
    feed a b j=prefixTape (record (a j) (b j)) (feed a b (j+1)) := by
  funext i
  by_cases l : i<660
  · rw [feed,Nat.div_eq_of_lt l,Nat.add_zero,Nat.mod_eq_of_lt l]
    exact early _ _ _ _ (by rw [(spans _ _).2.2.2];exact l)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 660≤i)
  have t := late (record (a j) (b j)) (feed a b (j+1)) r
  rw [(spans _ _).2.2.2] at t
  rw [t,feed,feed,show j+(660+r)/660=j+1+r/660 by omega,
    show (660+r)%660=r%660 by omega]

theorem passiveAll (w : List Bool) (s : Tape) :
    Repeat.unscan history (prefixTape w s)=prefixTape w (Repeat.unscan history s) := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [prefixTape,passive,ih,prefixTape]

theorem stable (a b : Bits) (j : Nat) : Stable (feed a b j) := by
  unfold Stable
  funext i
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    rw [expose a b j,passiveAll]
    by_cases h : i<660
    · exact early _ _ _ _ (by rw [(spans _ _).2.2.2];exact h)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 660≤i)
    rw [←(spans (a j) (b j)).2.2.2,late,late]
    exact ih _ (by omega) _

def head (c : Bool) : Nat := if c then 0xf67f else 0xf47f
def input (c : Bool) (a b : Bits) := Rec.concat (head c).testBit 16 (feed a b 0)

theorem boot (c : Bool) (a b : Bits) :
    Mark (input c a b) 16 (register c) ∧ drop (input c a b) 16=feed a b 0 := by
  have t : Window (input c a b) 0 (14+2) (head c).testBit := by
    intro i l
    rw [Nat.zero_add]
    exact if_pos l
  refine ⟨⟨Live.fits_ok t ?_⟩,Rec.tail _ _ _⟩
  cases c <;> decide +kernel

theorem pin (c : Bool) (a b : Bits) :
    input c a b 9=c ∧ RingScan.replace (input false a b) 9 c=input c a b := by
  refine ⟨by cases c <;> rfl,?_⟩
  have g (i : Fin 16) (v : Bool) :
      (if i.val=9 then v else (head false).testBit i.val)=(head v).testBit i.val := by
    decide +revert +kernel
  funext i
  rw [RingScan.replace,input,input,Rec.concat,Rec.concat]
  by_cases l : i<16
  · rw [if_pos l,if_pos l]
    exact g ⟨i,l⟩ c
  simp only [if_neg l,if_neg (by omega : i≠9)]

theorem period (c : Bool) (a b : Bits) (m p : Nat)
    (u : ∀j,m≤j → a (j+p)=a j) (v : ∀j,m≤j → b (j+p)=b j) :
    Repeats (input c a b) (16+660*m) (660*p) := by
  intro i l
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 16≤i by omega)
  rw [Nat.add_assoc]
  change drop (input c a b) 16 (r+660*p)=drop (input c a b) 16 r
  rw [(boot c a b).2]
  simp only [feed,Nat.zero_add]
  rw [Nat.add_mul_div_left _ _ (by decide : 0<660),Nat.add_mul_mod_self_left,
    u _ (by omega),v _ (by omega)]

end Field

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
