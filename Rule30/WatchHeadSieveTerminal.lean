import Rule30.WatchHeadSieveWire

/-! The final singleton uses the ordinary moving Queue reader with
a three-entry program, header 215 and four ticks per strobe. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
open Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)
def roof (w : Word) := Ray.walk (215<<<10) (1+4*launch 0 w)
def charge (w : Word) := 0x7c980+2^19*roof w
def start (w : Word) := station (charge w)
def encode := Watched.Control.encoding (fun _ => []) (fun w => seed (charge w))

theorem mounted (w : Word) : encode.row w=start w := by
  rw [encode,Watched.Control.encoded _ _ _ (by rfl)]
  rfl

theorem enabled (w : Word) : allowed (charge w) := by
  rw [allowed,show charge w%32=0 by unfold charge;omega];decide

theorem top (w : Word) : Fast.Top (start w) 46 (roof w) := by
  intro i
  change Watched.Control.build (Watched.Control.ground 0) (seed (charge w)) (46+↑i)=_
  rw [show (46:Int)+↑i=1+↑(45+i:Nat) by omega,Watched.Control.right,
    ←Nat.testBit_shiftRight,Nat.shiftRight_eq_div_pow,
    show seed (charge w)/2^45=roof w by
      have h : (profile 0).1<2^26 := by decide
      rw [seed,charge];omega]

theorem wall (w : Word) : Tail (start w) 0 := by
  intro i
  change Watched.Control.build (Watched.Control.ground 0) (seed (charge w)) (0-↑i)=_
  rw [Int.zero_sub,Watched.Control.left]

def clock (k : Bool) : Fast.Clock where
  x := start [k]
  d := 56
  P := 4
  E := launch 0 [k]
  B := fun j => witness 0 56 (2^(j+2))
  H := Fast.Top.returns (k:=10) (top _) (by cases k <;> decide +kernel)
  L := by
    intro j
    rw [show 4*2^j=2^(j+2) by rw [Nat.pow_add,Nat.mul_comm]]
    exact (wall _).changed 56 _

private def payload (n : Nat) : Word :=
  List.ofFn fun z : Fin (n*prog.size) =>
    let i : Fin prog.size := ⟨z.val/n%prog.size,Nat.mod_lt _ prog.positive⟩
    (signals (prog.rules i)).testBit (z.val%n)

theorem commands : Queue.data prog=[true,true,false,true,false,true] := by
  have e : Queue.width prog=2 := by
    change max (Nat.log2 3) (max (Nat.log2 2) (max (Nat.log2 2) 0))+1=2
    simp [Nat.log2]
  change payload (Queue.width prog)=_
  rw [e]
  decide +kernel

theorem table (k : Bool) : (clock k).Enabled prog := by
  apply (clock k).calibration (k:=10) (top _) rfl
  rw [commands]
  cases k <;> decide +kernel

theorem reader (k : Bool) :
    Halts CTS.next goal.marked (CTS.initial prog [k]) ↔ ∃ m, (clock k).Report 3 (Queue.data prog).length 1 m 0 :=
  (clock k).observer (p:=goal) (table k) rfl

theorem senderRay (k : Bool) : (clock k).tap 4=46 := by
  apply (clock k).locate (top _) 4
  cases k <;> decide +kernel

theorem generated :
    (clock true).Move 3 (Queue.data prog).length ((clock true).row 0) 49 ∧
    (clock true).Mark 3 1 ((clock true).row 49) ∧
    Rightmost ((clock true).row 49) ((clock true).row 33) 46 ∧
    run (start [true]) 196 242=false := by
  refine ⟨((clock true).move (table true) (n:=0) (j:=0) (b:=true) (w:=[]) rfl 49).mpr rfl,
    ((clock true).mark (p:=goal) (s:=CTS.next (CTS.initial prog [true])) (n:=49)
      ⟨3,rfl,rfl⟩).mp ⟨rfl,rfl⟩,?_,?_⟩
  · rw [←senderRay true]
    exact (clock true).contrast (j:=3) (w:=[]) rfl rfl
  exact ((top [true]).run 196 0).trans (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve.Blocks
