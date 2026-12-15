import Rule30.WatchHeadFirstMark

/-!
The common receiver occupies sites 1 through 28 and the common spacer
29 through 45. Sites 46 through 68 carry the first eight tap levels and
the two-entry header. The background on the left is the ordinary period
155 wall. Everything to the right is zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.FirstMark
open Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)

def upper (w : Word) := Ray.walk (55<<<17) (1+4*launch 0 w)
def load (w : Word) := 0x1aa82 + 2^17*upper w
def start (w : Word) := installed (load w)
def encode := Watched.Control.encoding (fun _ => []) (fun w => pack (load w))

theorem prepared (w : Word) : encode.row w=start w := by
  rw [encode,Watched.Control.encoded _ _ _ (by rfl)]
  rfl

theorem charged (w : Word) : valid (load w) := by
  have h : load w%16=2 := by unfold load; omega
  simp [valid,h]

theorem top (w : Word) : Fast.Top (start w) 46 (upper w) := by
  intro i
  rw [start,show (46:Int)+↑i=29+↑(17+i:Nat) by omega,loaded,load,Nat.add_comm,
    Nat.testBit_two_pow_mul_add _ (by decide : 0x1aa82<2^17),if_neg (by omega),
    Nat.add_sub_cancel_left]

theorem wall (w : Word) : Tail (start w) 0 := by
  intro i
  rw [start,installed,Int.zero_sub,Watched.Control.left]

def boardOf (k : Input) : Fast.Clock where
  x := start (tape k)
  d := 63
  P := 4
  E := launch 0 (tape k)
  B := fun j => witness 0 63 (2^(j+2))
  H := Fast.Top.returns (k:=17) (top _) (by cases k <;> decide +kernel)
  L := by
    intro j
    rw [show 4*2^j=2^(j+2) by rw [Nat.pow_add,Nat.mul_comm]]
    exact (wall _).changed 63 _


private def payload (n : Nat) : Word :=
  List.ofFn fun z : Fin (n*prog.size) =>
    let i : Fin prog.size := ⟨z.val/n%prog.size,Nat.mod_lt _ prog.positive⟩
    (signals (prog.rules i)).testBit (z.val%n)

theorem commands : Queue.data prog=[true,true,false,true] := by
  have e : Queue.width prog=2 := by
    change max (Nat.log2 3) (max (Nat.log2 2) 0)+1=2
    simp [Nat.log2]
  change payload (Queue.width prog)=_
  rw [e]
  decide +kernel

theorem table (k : Input) : (boardOf k).Enabled prog := by
  apply (boardOf k).calibration (k:=17) (top _) rfl
  rw [commands]
  cases k <;> decide +kernel

theorem retained (k : Input) : (boardOf k).tap 7=46 := by
  apply (boardOf k).locate (top _) 7
  cases k <;> decide +kernel

theorem senderRay (k : Input) : (boardOf k).tap 4=53 := by
  apply (boardOf k).locate ((top _).higher 7) 4
  cases k <;> decide +kernel

theorem reader (k : Input) :
    marked (tape k) ↔
    ∃ m, (boardOf k).Report 2 (Queue.data prog).length 1 m 0 :=
  (boardOf k).observer (p:=goal) (table k) rfl


theorem firstWrite :
    Rightmost ((boardOf .i).row 49) ((boardOf .i).row 33) 53 := by
  rw [←senderRay .i]
  exact (boardOf .i).contrast (j:=3) (w:=[]) rfl rfl

theorem secondWrite :
    Rightmost ((boardOf .iz).row 385) ((boardOf .iz).row 257) 46 := by
  rw [←retained .iz]
  exact (boardOf .iz).front 257 7

set_option maxRecDepth 7800 in
theorem bits :
    run (start [true]) 196 249=false ∧
    run (start [true,false]) 1540 1586=true := by
  have g := (top [true]).run 196 7
  have e := (top [true,false]).run 1540 0
  refine ⟨g.trans ?_,e.trans ?_⟩ <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.FirstMark
