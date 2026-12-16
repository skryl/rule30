import Rule30.CyclicScanHornSirenKeys

/-! One program works for the two input bits. The five kinds of instruction can follow each other in any order. At every pop the same site reads the head, then the same emitter writes the packet. -/
namespace Rule30.CyclicScan.HornSiren
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
open Rotor.Front.Pair.Compass.Siren (flag Burst)
open Key
set_option Elab.async false

abbrev Plan := Nat → Key

def command (q r : Key) : Nat → Op
  | 0 => op 5
  | 1 => op 26
  | 2 => op 25
  | 3 => op 26
  | 4 => opcode 5
  | 5 => op (link q r).1
  | _ => op (link q r).2

def script (s : Plan) : Feed := fun i => command (s (i/7)) (s (i/7+1)) (i%7)
def begins (s : Plan) (b : Bool) := before (s 0) b

def Ready (x : Row) (s : Plan) (b : Bool) := Aligned x (script s) 0 (begins s b)
def row (s : Plan) (b : Bool) := place (supply (script s) 0) (begins s b)

def readTime (k : Nat) := period*(7*k)
def writeTime (k : Nat) := period*(7*k+3)
def dateAt (k : Nat) := anchor (7*k+4)

theorem initial (s : Plan) (b : Bool) : Ready (row s b) s b := Home.Nine.initial _ _ _

theorem lookup (s : Plan) (k d : Nat) (h : d<7) :
    script s (7*k+d)=command (s k) (s (k+1)) d := by
  rw [script,show (7*k+d)/7=k by omega,show (7*k+d)%7=d by omega]

theorem emitAt (s : Plan) (k : Nat) (b : Bool) :
    state (script s) (7*k) (before (s k) b) 3=afterWrite (s k) b := by
  rw [state,state,state,state,lookup _ _ _ (by decide),lookup _ _ _ (by decide),
    lookup _ _ _ (by decide)]
  exact generated _ _

theorem bridgeAt (s : Plan) (k : Nat) (b : Bool) :
    state (script s) (7*k) (before (s k) b) 7=before (s (k+1)) b := by
  rw [state,state,state,state,emitAt,lookup _ _ _ (by decide),lookup _ _ _ (by decide),
    lookup _ _ _ (by decide),lookup _ _ _ (by decide)]
  exact returned _ _ _

theorem reading (s : Plan) (k : Nat) (b : Bool) :
    state (script s) 0 (begins s b) (7*k)=before (s k) b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,Program.combine,Nat.zero_add,ih,bridgeAt]

theorem writing (s : Plan) (k : Nat) (b : Bool) :
    state (script s) 0 (begins s b) (7*k+3)=afterWrite (s k) b := by
  rw [Program.combine,Nat.zero_add,reading,emitAt]

variable {x : Row} {s : Plan} {b : Bool}

theorem Ready.here (g : Ready x s b) (k : Nat) :
    Aligned (run x (readTime k)) (script s) (7*k) (before (s k) b) := by
  have h := Aligned.after g (7*k)
  rw [Nat.zero_add,reading] at h
  exact h

theorem Ready.post (g : Ready x s b) (k : Nat) :
    Aligned (run x (writeTime k)) (script s) (7*k+3) (afterWrite (s k) b) := by
  have h := Aligned.after g (7*k+3)
  rw [Nat.zero_add,writing] at h
  exact h

theorem Ready.head (g : Ready x s b) (k : Nat) :
    run x (readTime k) 7=(!on (s k) b) :=
  ((g.here k).word 7 ((by decide : ∀i,7<width i) _)).symm.trans
    (liveHead _ _)

end Rule30.CyclicScan.HornSiren
