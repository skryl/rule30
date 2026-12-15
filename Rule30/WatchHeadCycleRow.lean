import Rule30.WatchHeadCycleSource

/-!
Period one in the moving frame. Read the two literal entry bits
at the right edge and append one padding zero to each. The lower
wall still guarantees an unbounded sequence of calibrated taps.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Cycle
open Pulse (Word)
open FirstMark (Input tape)
open Watched.Control.Motion.Vault (Ray.walk)

def upper (w : Word) := Ray.walk (1<<<16) (1+launch 0 w)
def load (w : Word) := 0x4f6fe + 2^19*upper w
def start (w : Word) := installed (load w)
def encode := Watched.Control.encoding (fun _ => []) (fun w => pack (load w))

theorem prepared (w : Word) : encode.row w=start w := by
  rw [encode,Watched.Control.encoded _ _ _ (by rfl)]
  rfl

theorem charged (w : Word) : valid (load w) := by
  have h : load w%16=14 := by unfold load; omega
  simp [valid,h]

theorem top (w : Word) : Fast.Top (start w) 48 (upper w) := by
  intro i
  rw [start,show (48:Int)+↑i=29+↑(19+i:Nat) by omega,loaded,load,Nat.add_comm,
    Nat.testBit_two_pow_mul_add _ (by decide : 0x4f6fe<2^19),if_neg (by omega),
    Nat.add_sub_cancel_left]

theorem wall (w : Word) : Tail (start w) 0 := by
  intro i
  rw [start,installed,Int.zero_sub,Watched.Control.left]

def boardOf (k : Input) : Fast.Clock where
  x := start (tape k)
  d := 64
  P := 1
  E := launch 0 (tape k)
  B := fun j => witness 0 64 (2^j)
  H := Fast.Top.returns (k:=16) (top _) (by cases k <;> decide +kernel)
  L := by
    intro j
    rw [Nat.one_mul]
    exact (wall _).changed 64 _

theorem retained (k : Input) : (boardOf k).tap 7=48 := by
  apply (boardOf k).locate (top _) 7
  cases k <;> decide +kernel

theorem senderRay (k : Input) : (boardOf k).tap 4=57 := by
  apply (boardOf k).locate ((top _).higher 9) 4
  cases k <;> decide +kernel

def entry (x : Row) (i : Fin prog.size) : Word := [x (64+↑i.val),false]

theorem commands (k : Input) (n : Nat) (i : Fin prog.size) :
    entry ((boardOf k).row n) i=prog.rules i := by
  have g := (boardOf k).fixed n (64+↑i.val) (by change (64:Int)≤_; omega)
  change _=start (tape k) (64+↑i.val) at g
  rw [entry,g,show (64:Int)+↑i.val=48+↑(16+i.val:Nat) by omega,top]
  have l : i.val<2 := i.isLt
  have d : i.val=0 ∨ i.val=1 := by omega
  change [_,false]=[decide (i.val=0),false]
  rcases d with e|e <;> rw [e] <;> cases k <;> decide +kernel

theorem generated :
    Rightmost ((boardOf .i).row 305) ((boardOf .i).row 289) 57 := by
  rw [←senderRay .i]
  exact (boardOf .i).contrast (j:=3) (w:=[false]) rfl rfl

theorem original :
    Rightmost ((boardOf .ii).row 2433) ((boardOf .ii).row 2417) 57 := by
  rw [←senderRay .ii]
  exact (boardOf .ii).contrast (j:=3) (w:=[true,false]) rfl rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Cycle
