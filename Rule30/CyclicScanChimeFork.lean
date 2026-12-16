import Rule30.CyclicScanChimeRise

/-! The bit at site −6 three ticks after contact selects the alarm. These finite windows follow a single flip at that site, including all incoming seam continuations. -/
namespace Rule30.CyclicScan.Chime
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

open Difference (Calibrated Lower stop)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter (splice)
open CyclicBank (edit)
variable {x : Row} {k t a n p : Nat} {w : List Bool}

def fork (x : Row) (a : Nat) := splice (run x) (a+3) (edit (run x (a+3)) (-6))
def sample (y : Nat → Row) (a : Nat) := ∀i : Fin 9, y (a+i.val) (-4)=signal i.val

def coast : Nat := 0x41555555
def packet (p : Nat) := 2^32*p+coast
def flipped (p : Nat) := roll (packet p) 3 ^^^ 2^37
def tap (p u : Nat) :=
  if u<3 then (roll (packet p) u).testBit (42-u)
  else (roll (flipped p) (u-3)).testBit (42-u)

theorem bank (e : Calibrated x k w) (l : Lower x k w.length)
    (h : k≤w.count true) :
    Strip (run x (stop k w.length)) (-46) 32 coast := by
  have g : ∀i : Fin 32, Difference.target (31-i.val)=coast.testBit i.val := by decide +kernel
  intro i hi
  have z := Difference.trace e l h (stop k w.length) 0 rfl (31-i)
  rw [frame,Difference.gate,show -14-↑(stop k w.length)-↑(31-i)-1+
    ↑(stop k w.length)= -46+↑i by omega,Difference.rewind] at z
  exact z.trans (g ⟨i,hi⟩)

theorem change (h : Strip (run x a) (-46) (32+n) (packet p)) :
    Strip (fork x a (a+3)) (-43) (26+n) (flipped p) := by
  intro i hi
  have z := Difference.history h 3 i (by omega)
  rw [frame,←run_add,show (-46:Int)+↑i+↑(3:Nat)= -43+↑i by omega] at z
  rw [fork,splice.same,edit,flipped,Nat.testBit_xor,Nat.testBit_two_pow,z]
  by_cases b : i=37
  · rw [if_pos (by omega),decide_eq_true (by omega),Bool.xor_true]
  rw [if_neg (by omega),decide_eq_false (by omega),Bool.xor_false]

theorem gateRead (hn : 12≤n) (h : Strip (run x a) (-46) (32+n) (packet p)) :
    run x (a+3) (-6)=(roll (packet p) 3).testBit 37 := by
  have z := Difference.history h 3 37 (by omega)
  rw [frame,←run_add] at z
  exact z

theorem trace (h : Strip (run x a) (-46) (32+n) (packet p))
    (ht : t+11≤n) (u : t≤42) :
    fork x a (a+t) (-4)=tap p t := by
  rw [tap]
  split
  next b =>
    have z := Difference.history h t (42-t) (by omega)
    rw [frame,←run_add,show (-46:Int)+↑(42-t)+↑t= -4 by omega] at z
    rw [fork,splice.left (by omega),z]
  next b =>
    have z := Difference.history (change h) (t-3) (42-t) (by omega)
    rw [frame,show (-43:Int)+↑(42-t)+↑(t-3)= -4 by omega,fork,←splice.after,
      show a+3+(t-3)=a+t by omega] at z
    exact z

end Rule30.CyclicScan.Chime
