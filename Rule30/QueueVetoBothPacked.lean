import Rule30.QueueVetoBothMovie

/-! Kernel evaluation of exact source half-lines, with a restart
after each of the two optional interventions. -/
namespace Rule30.QueueVeto.Both
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Penta.Match.Tide (Lane Drives)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Pin.Passage (Verdict)
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
open TideKernel (blocks cycleBit)
open Tidepool (Pool drive)

namespace Packed

def few (v d : Nat) : Nat → Nat
  | 0 => v
  | n+1 => cycleBit (few v d n) (drive (d+n)).toNat

def advance (v n : Nat) := few (blocks v (n/11)) 0 (n%11)
def bitMask (a : Nat) (b : Bool) := if b then 1 <<< (a-6) else 0
def change (v t a : Nat) (b : Bool) (n : Nat) :=
  few ((advance v t) ^^^ bitMask a b) (t%11) n

variable {x : Row} {v t d a n : Nat}

theorem extra (h : Lane x v) (g : ∀i<n,run x i 5=drive (d+i)) :
    Lane (run x n) (few v d n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have q := (ih fun i l => g i (by omega)).forward
    rw [g n (by omega)] at q
    exact q

theorem lane (h : Lane x v) (p : Pool x) (t : Nat) : Lane (run x t) (advance v t) := by
  have q : Lane (run x 0) v := h
  have g : Drives x 0 := by intro u;rw [Nat.zero_add,Tidepool.neighborhood p]
  have f := q.blocksAt g (by decide) (t/11)
  rw [Nat.zero_add] at f
  have w : Lane (run (run x (11*(t/11))) (t%11)) (advance v t) := by
    apply extra f (d:=0)
    intro i l
    rw [←run_add,Tidepool.neighborhood p,drive,drive,
      show (11*(t/11)+i)%11=(0+i)%11 by omega]
  rwa [←run_add,Nat.div_add_mod] at w

theorem edit (h : Lane (run x t) v) (g : 6≤a) (b : Bool) :
    Lane (touch x t (↑a+0) b) (v ^^^ bitMask a b) := by
  intro j
  cases b
  · simp [touch,bitMask,h j]
  rw [touch,if_pos rfl,veto,h j,bitMask,if_pos rfl,
    Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow]
  by_cases z : j=a-6
  · rw [if_pos (by omega),decide_eq_true (by omega)]
    simp
  rw [if_neg (by omega),decide_eq_false (by omega)]
  simp

theorem changed (h : Lane x v) (p : Pool x) (b : Bool) (g : 8+n≤a) :
    Lane (run (touch x t (↑a+0) b) n) (change v t a b n) := by
  apply extra (edit (lane h p _) (by omega) b) (d:=t%11)
  intro i l
  rw [untouched _ _ _ _ _ (by omega),Tidepool.neighborhood p,drive,drive,
    show (t+i)%11=(t%11+i)%11 by omega]

def start (a b : Bool) := literal a b <<< 2
def previous (a b i : Bool) := change (start a b) 512 A i 5
def readB (a b i : Bool) := advance (previous a b i) 763
def output (a b i j : Bool) :=
  (advance (change (previous a b i) 763 B j 7) (date-1287)).testBit 0

variable (a b i j : Bool)

theorem initial : Lane (Tidepool.input (feed a b)) (start a b) := by
  intro r
  refine Tidepool.tape (n:=r+1) ?_ r (by omega)
  intro s _
  simp [feed]

theorem first : Lane (pastA (Tidepool.input (feed a b)) 0 i) (previous a b i) :=
  changed (initial a b) (Tidepool.pool _) i (by decide)

theorem later :
    run (pastA (row a b) shift i) 763 (↑B+shift)=(readB a b i).testBit (B-6) := by
  have r := lane (first a b i) (resetA (Tidepool.pool _) i) 763 (B-6)
  have h := (afterA (feed a b) i).upper.runEq 763 (↑B) (by unfold boundary;decide)
  exact h.trans r

theorem endBit :
    final (Tidepool.input (feed a b)) 0 i j 6=output a b i j := by
  have l := changed (t:=763) (a:=B) (n:=7)
    (first a b i) (resetA (Tidepool.pool _) i) j (by decide)
  exact lane l (resetB (Tidepool.pool _) i j) (date-1287) 0

end Packed

end Rule30.QueueVeto.Both
