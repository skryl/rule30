import Rule30.BobbinRelayRailTwentyThreeParallelFieldCrystalDialAdvance

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Concrete Rule 30 realization on a finite patch of zeros. The count
source ends before the phase word. Its cells are completely independent
of the phase and target. The target occupies one physical site.
-/

namespace Field.Crystal.Dial
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r l m w j : Nat} {u v z a b : Trace}

def cut (i : Nat) := 16+56*i
def target (i k : Nat) := cut i+pin quick (k+1)

def raw (i k : Nat) (a b : Bool) :=
  Machine.Fixed.load i false (install quick k a b empty)

def board (i k : Nat) (a b : Bool) := RingScan.row (raw i k a b)

theorem start (i k : Nat) (a b : Bool) :
    Feeds quick (raw i k a b) (cut i) i ∧
    drop (raw i k a b) (cut i)=install quick k a b empty := by
  obtain ⟨h,d⟩ := Machine.Fixed.launch i false (install quick k a b empty)
  exact ⟨qfeeds h.pulses,d⟩

theorem independent (i k : Nat) (a b c d : Bool) :
    ∀j<cut i,raw i k a b j=raw i k c d j :=
  Digit.Gate.Pin.together _ _ i

theorem cover (i k : Nat) (a b : Bool) (j : Nat) (l : pin quick (k+1)<j) :
    raw i k a b (cut i+j)=false := by
  change drop (raw _ _ _ _) _ _=_
  rw [(start i k a b).2,install,payload,Rec.concat,if_neg (by omega),Rec.concat,if_neg (by omega)]
  rfl

theorem layout (i k : Nat) (a b : Bool) (j : Nat) :
    raw i k a b j=if j=target i k then b else raw i k a false j := by
  by_cases e : j<cut i
  · rw [if_neg (by unfold target;omega)]
    exact independent _ _ _ _ _ _ _ e
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
  have g (f : Bool) : raw i k a f (cut i+m)=install quick k a f empty m :=
    congrFun (start i k a f).2 m
  by_cases h : m<pin quick (k+1)
  · rw [if_neg (by unfold target;omega),g,g]
    simp [install,payload,Rec.concat,h]
  by_cases h' : m=pin quick (k+1)
  · rw [if_pos (by unfold target;omega),g,install,payload,Rec.concat,if_neg h,Rec.concat,if_pos (by omega)]
  rw [if_neg (by unfold target;omega),cover _ _ _ _ _ (by omega),cover _ _ _ _ _ (by omega)]

theorem single (i k : Nat) (a b : Bool) (z : Int) :
    board i k a b z=if z= -↑(target i k) then b else board i k a false z := by
  rw [board,board,RingScan.row,RingScan.row]
  by_cases h : 0<z
  · simp [h,show z≠ -↑(target i k) by omega]
  rw [if_neg (show ¬(z>0) from h),if_neg (show ¬(z>0) from h),layout i k a b]
  simp [show (-z).toNat=target i k ↔ z= -↑(target i k) by omega]

theorem finite (i k : Nat) (a b : Bool) (z : Int) (h : z< -↑(target i k) ∨ 0<z) :
    board i k a b z=false := by
  rw [board,RingScan.row]
  split
  · rfl
  unfold target at h
  rw [show (-z).toNat=cut i+((-z).toNat-cut i) by omega]
  exact cover _ _ _ _ _ (by omega)

theorem physical (i k l : Nat) (a b c : Bool) (e : date k l c≤i) :
    let t := 12*date k l c
    Rule30.run (board i k a b) t (↑t-↑(target i k))=(b ^^ (a && c)) ∧
    Rule30.run (board i k a b) t (↑t-↑(cut i+pin quick k))=(a ^^ delta quick k 0 ^^ c) := by
  have g (r : Nat) : Rule30.run (board i k a b) (12*date k l c)
      (↑(12*date k l c : Nat)-↑r)=steps (raw i k a b) (time quick (date k l c)) r := by
    rw [show time quick (date k l c)=12*date k l c by rfl]
    simpa only [board,RingScan.atTime,Cascade.frame,Int.zero_add] using
      congrFun (run_eq (raw i k a b) (12*date k l c)) r
  obtain ⟨h,d⟩ := start i k a b
  exact ⟨(g _).trans (control h d l c e),(g _).trans (state h d l c e)⟩

end Field.Crystal.Dial

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
