import Rule30.CompassGrowthCounterRaceSelectPress
import Rule30.CompassGrowthCounterWaveSeed

/-!
A second decision at a fixed socket. Both inputs are disjoint.
The X field carries a constant zero at the right end of its patch.
The periodic wall on the right transports this zero to the socket.
The lower guard is recovered from a fixed pad and the two earlier
boundary histories. It never queries either terminal.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
open Queue.Flare (bit Socket)
open Stop.Wave (pad back previous)
open Ruler (frame)

def clock (i : Nat) := 22*2^i
def change (i : Nat) := 209*clock i+55
def due (i : Nat) := 209*clock i+26
def right (i : Nat) : Int := 13-↑(change i)

theorem next (i : Nat) : clock (i+1)=2*clock i := by
  unfold clock
  rw [Nat.pow_succ]
  omega

theorem order {i j : Nat} (a : i≤j) : clock i≤clock j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) a)

theorem twice {i j : Nat} (a : i<j) : 2*clock i≤clock j := by
  rw [←next];exact order a

theorem room (i : Nat) : 22≤clock i := order (Nat.zero_le i)

theorem wall (x : Nat) (j : Int) : run ether (change x) j=ether j := by
  rw [periodic,ether]
  apply Queue.Flare.same
  unfold change clock
  omega

def source (x : Nat) := Growth.replace ether (right x) false

def guard (x : Nat) : Nat → Nat → Bool
  | 0 => pad
  | k+1 =>
    let z := frame (source x) (change x-(k+1))
    back (z (right x)) (z (right x+1)) (guard x k)

def lower (x : Nat) : Row := fun j =>
  if j<right x then guard x (change x) (right x-j).toNat else source x j

/-- The mathematical output is tracked by finite control. -/
def phase (x : Nat) : Fin 13 := ⟨(2*2^x)%13,by omega⟩
def advance (r : Fin 13) : Fin 13 := ⟨(2*r.val)%13,by omega⟩
def out (r : Fin 13) := !bit (25-55-11*↑r.val)

theorem advance_phase (i : Nat) : phase (i+1)=advance (phase i) := by
  apply Fin.ext
  dsimp [phase,advance]
  rw [Nat.pow_succ]
  omega

theorem atRight (x : Nat) : ether (right x)= !(out (phase x)) := by
  simp only [ether,right,out,phase,Bool.not_not]
  apply Queue.Flare.same
  unfold change clock
  omega

variable (x : Nat)

theorem fixed : lower x (right x)=false := by
  simp [lower,source,Growth.replace]

theorem boundary {t : Nat} {j : Int} (h : right x+↑t≤j) :
    run (lower x) t j=run (source x) t j := by
  apply light_cone
  intro i a _
  rw [lower,if_neg (by omega)]

theorem under {t : Nat} {j : Int} (h : right x+↑t<j) :
    run (lower x) t j=run ether t j := by
  rw [boundary _ (by omega)]
  apply light_cone
  intro i a _
  rw [source,Growth.replace,if_neg (by omega)]

theorem literal (t : Nat) :
    run (lower x) t (right x+↑t)=(run ether t (right x+↑t) ^^ ether (right x)) := by
  induction t with
  | zero => simp [run,fixed]
  | succ t ih =>
    rw [run,run,step,step,show right x+↑(t+1:Nat)-1=right x+↑t by omega,
      ih,under _ (by omega),under _ (by omega)]
    exact (by decide : ∀ a b c d : Bool, localRule (a ^^ b) c d=(localRule a c d ^^ b)) _ _ _ _

theorem arrived : run (lower x) (change x) 13=out (phase x) := by
  have a := literal x (change x)
  rw [show right x+↑(change x)=13 by unfold right;omega,wall,
    show ether 13=true by decide +kernel,atRight] at a
  simpa using a

/-- The inverse recurrence cancels on every positive distance.
There is no constraint or lookahead at distance zero. -/
theorem forward {t k : Nat} (a : t+k=change x) (n : Nat) (b : 0<n) :
    run (lower x) t (right x-↑n+↑t)=guard x k n := by
  induction t generalizing k n with
  | zero =>
    rw [run,lower,if_pos (by omega),show (right x-(right x-↑n+↑(0:Nat))).toNat=n by omega,
      show change x=k by omega]
  | succ t ih =>
    have h (m : Nat) : run (lower x) t (right x-↑m+↑t)=guard x (k+1) m := by
      by_cases hm : 0<m
      · exact ih (by omega) _ hm
      rw [show m=0 by omega]
      simp only [Int.natCast_zero,Int.sub_zero,boundary x (Int.le_refl _),guard,back,
        show change x-(k+1)=t by omega,frame]
    rw [run,step,show right x-↑n+↑(t+1:Nat)-1=right x-↑n+↑t by omega,
      show right x-↑n+↑(t+1:Nat)=right x-↑(n-1:Nat)+↑t by omega,h,h]
    match n with
    | 1 =>
      rw [show right x-↑(1-1:Nat)+↑t+1=right x+1+↑t by omega,boundary x (by omega)]
      simp [guard,back,frame,show change x-(k+1)=t by omega,localRule]
    | m+2 =>
      rw [show right x-↑(m+2-1:Nat)+↑t+1=right x-↑m+↑t by omega,h]
      simp [guard,back,localRule]

def target (b : Bool) := Growth.replace stopRow 13 b

theorem complete : run (lower x) (change x)=target (out (phase x)) := by
  funext j
  rw [target,Growth.replace]
  split
  · rename_i e
    rw [e,arrived]
  by_cases p : 13<j
  · rw [under _ (by unfold right;omega),wall,stopRow,Growth.replace,if_neg (by omega)]
  have f := forward x (t:=change x) (k:=0) (by omega) (13-j).toNat (by omega)
  rw [show right x-↑(13-j).toNat+↑(change x)=j by unfold right;omega,guard,pad] at f
  rw [f]
  split
  · rw [stopRow,Growth.replace,if_neg (by omega),ether]
    apply Queue.Flare.same
    omega
  have g := (by decide +kernel : ∀ q : Fin 7,
    (48:Nat).testBit (7-((13:Int)-(6+↑q.val)).toNat)=stopRow (6+↑q.val))
      ⟨(j-6).toNat,by omega⟩
  dsimp only at g
  rwa [show (6:Int)+↑(j-6).toNat=j by omega] at g

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
