import Rule30.BobbinLogicTailTrio

/-! Three low residues, one remaining word per five copies.
The adapters steer the seven-sweep selector in the same run. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio
open Drift (Sends)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000

def unit : Tape := [0,0,1,3,2,2,3]
def grow : Tape := [3,3,4,3,4,2,4,4,4,4,4,4,4,4,4,4,1,0]

def digit (i : Site) : Nat :=
  match i.val with
  | 0 => 3
  | 1 => 1
  | _ => 4

def entering (i : Site) : Tape :=
  match i.val with
  | 0 => [0,2,4,4,1,2,1,2,0,2,2,3,1,3,1,4,4,4,4,4,3,3,0,4,1,3,1,4,4,4,4,4,4,3,3,2]
  | 1 => [0,3,2,4,4,4,1,4,2,0,1,0,3,1,4,1,1,1,0,4,2,3,4,4,4,4,3,3,3,1,4,4,4,3,3,4]
  | _ => [0,4,3,4,3,3,3,3,3,4,4,4,4,4,4,4,4,4,4,4,4,1,1,3,1,2,1,2,1,3,4,4,4,4,4,4,4,4,1,2,4,1,2,4,4,1,0,1,4,4,4,4,4,4,4,4,3,3,2]

def leaving (i : Site) : Tape :=
  match i.val with
  | 0 => [1,2,4,4,1,2,4,0,3,4,2,0,2,4,1,4,4,4,4,4,3,3,0,4,1,3,1,4,4,4,4,4,4,3,3,2]
  | 1 => [2,3,4,4,4,4,1,0,2,1,3,0,0,1,2,0,1,2,1,4,2,3,4,4,4,4,3,3,1,1,4,4,4,3,3,0]
  | _ => [3,2,3,4,3,3,2,2,2,4,4,4,4,4,4,4,4,4,4,4,4,1,1,3,1,1,1,1,1,1,4,4,4,4,4,4,4,4,1,4,4,1,4,4,4,1,1,1,4,4,4,4,4,4,4,4,3,3,2]

def source (i : Site) : Tape :=
  match i.val with
  | 0 => [0,3,3,2,0,2,4,1,4,4,4,4,4,3,3,0,4,1,3,1,4,4,4,4,4,4,3,3,2]
  | 1 => [2,1,1,3,0,0,1,2,0,1,2,1,4,2,3,4,4,4,4,3,3,1,1,4,4,4,3,3,0]
  | _ => [4,3,0,4,4,4,4,4,4,4,4,4,4,4,1,1,3,1,1,1,1,1,1,4,4,4,4,4,4,4,4,1,4,4,1,4,4,4,1,1,1,4,4,4,4,4,4,4,4,3,3,2]

def sink (i : Site) : Tape :=
  match i.val with
  | 0 => [2,2,2,3,1,3,1,4,4,4,4,4,3,3,0,4,1,3,1,4,4,4,4,4,4,3,3,2]
  | 1 => [2,0,1,0,3,1,4,1,1,1,0,4,2,3,4,4,4,4,3,3,3,1,4,4,4,3,3,4]
  | _ => [0,2,3,4,4,4,4,4,4,4,4,4,4,1,1,3,1,2,1,2,1,3,4,4,4,4,4,4,4,4,1,2,4,1,2,4,4,1,0,1,4,4,4,4,4,4,4,4,3,3,2]

def pre (i : Site) : Digit :=
  match i.val with
  | 0 => 1
  | 1 => 3
  | _ => 0

def post (i : Site) : Digit :=
  match i.val with
  | 0 => 3
  | 1 => 4
  | _ => 2

def launchWord : Tape := [3,0,3,3,3,0,0,0,0,3,3,3,0,3,3,0,3,3,0,3,3,3,3,0,0,0,3,3,0,3,3,3,0,3,3,0,3,3,3,0,3,3,3,3,0,0,0,3,0,0,3,3,3,3,0,0,3,3,0,0,0,0,3,3,0,0,3,0,0,0,0,3,3,3,3,0,3,3,0,0,0,0,3,3,0,3,3,3,0,0,3,3,3,3,0,0,3,3,0,3,3,3,0,3,0,0,3,3,3,3,0,3,0,0,0,3,3,3,3,0,0,0,3,0,0,0,3,3,3,3,0,3,0,0,3,3,3,3,0,0,0,0,3,3,0,3,3,3,3,0,0,3,3,3,3,0,3,0,0,0,3,3,3,3,0,3,0,3,3,3,0,3,3,0,3,3,3,3,0,3,0,0,3,3,3,3,0,0,0,3,0,0,0,3,3,3,3]
def landWord : Tape := [3,0,0,3,3,3,3,0,0,3,0,0,0,3,3,3,3,0,0,3,0,0,0,0,3,3,3,0,0,3,3,0,0,0,3,3,3,3,0,3,0,0,0,3,3,3,3,0,0,0,0,3,0,0,0,3,3,3,3,0,0,0,3,0,3,3,0,3,3,0,0,0,3,3,3,0,3,3,0,3,0,3,3,3,3,0,0,3,0,0,3,3,3,3,0,0,0,3,0,0,0,3,3,3,3,0,0,3,0,0,0,3,3,3,3,0,0,0,3,0,0,0,3,3,3,3,0,0,3,0,0,0,0,3,3,3,3,0,0,0,0,3,0,0,0,0,3,3,3,3,0,3,0,3,3,3,3,0,3,3,3,0,3,3,0,3,0,0,3,0,3,3,3,3,0,0,3,3,3,0,0,0,3,3,0,0,3]
def launchCode : List Opcode := [0,0,0,0,1,1,1,2,2,2]
def landCode : List Opcode := [0,0,1,1,2,2]

theorem transfer : Sends grow [2] grow unit := by apply Reel.sound; decide +kernel

theorem head (i : Site) :
    Sends (entering i) (rep unit (digit i)) (leaving i) [] := by
  apply Reel.sound
  decide +revert +kernel

theorem body (i : Site) :
    Sends (leaving i) (rep unit 5) (leaving i) [2] := by
  apply Reel.sound
  decide +revert +kernel

theorem inlet (i : Site) :
    Sends (leaving i) launchWord ((stem i ++ [pre i]) ++ source i) [] := by
  apply Reel.sound
  decide +revert +kernel

theorem outlet (i : Site) :
    Sends ((stem i ++ [post i]) ++ sink i) landWord (entering i).tail [] := by
  apply Reel.sound
  decide +revert +kernel

def left := launchWord ++ deploy launchCode
def right := deploy landCode ++ landWord

theorem openGate (i : Site) : Sends (leaving i) left (pulse i ++ source i) [] := by
  have x : Sends (stem i ++ [pre i]) (deploy launchCode) (pulse i) [] := by
    apply ready
    decide +revert +kernel
  exact (inlet i).join (x.thenRun (Sends.empty _))

theorem closeGate (i : Site) :
    Sends (pulse i ++ sink i) right (entering i).tail [] := by
  have x : Sends (pulse i) (deploy landCode) (stem i ++ [post i]) [] := by
    apply ready
    decide +revert +kernel
  exact (x.thenRun (Sends.empty _)).join (outlet i)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Trio
