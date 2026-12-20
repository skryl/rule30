import Rule30.BobbinLogicReturnCallsBus

/-! One controller at the end of an arbitrarily long data word reads the
low bit and divides the remaining population by five in 81 sweeps.
The suffix and the six-phase adapters also work as open components. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages
open Drift (Sends convert realizes)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 2400000

def digit (b : Bool) : Nat := if b then 1 else 3
def unitWord : Tape := [0,3,0,4,0,3]
def units (n : Nat) := rep unitWord n
def suffix : Tape := [0,2,3,4,2,4,4,3]

def first (b : Bool) : Tape :=
  if b then [0,0,2,4,4,4]
  else [4,2,4,4,1,0]

def body (b : Bool) : Tape :=
  if b then [4,4,1,4,4,0,4,4,4,4,4,4,4,4,4,4,1,2,3,1,0,4,4,4,4,4,4,4,4,1,4,1,2,4,4,4,4,4,4,4,4,4,4,4,1,1,4,4,4,4,1,4,4,4,4,3,3,2,4,4,4,4,4,4,3,3,4]
  else [3,2,4,4,4,4,1,4,4,4,4,4,1,2,4,4,1,4,4,4,4,4,4,4,3,3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]

def toHead (b : Bool) : Tape :=
  if b then [4,0,3,4,4,4]
  else [3,2,1,3,0,0]

def toBody (b : Bool) : Tape :=
  if b then [4,1,3,2,4,4,4,4,4,4,4,4,4,4,4,1,0,3,4,0,4,4,4,4,4,4,4,4,1,0,1,1,4,4,4,4,4,4,4,4,4,4,4,1,3,4,4,4,4,1,1,4,4,4,3,3,4,4,4,4,4,4,4,3,3,3]
  else [2,0,0,4,4,1,4,4,4,4,4,1,2,4,4,1,2,4,4,4,4,4,4,3,3,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]

def left : Tape := [3,1,0,1,1,0,0,1,1,1,0,0,0,1,1,0,4,3,3,3,1,1,1,4,1,1,1,1,0,3,1,1,1,4,1,1,4,3,1,1,4,0,1,1]
def right : Tape := [0,1,1,1,1,4,1,1,0,1,0,0,1,1,0,0,0,2,1,2,2,4,0,3,3,0,0,3]

def rest (b : Bool) := body b ++ suffix
def toRest (b : Bool) := toBody b ++ suffix
def A' (b : Bool) := [3]++toHead b++toBody b
def X' (b : Bool) := first b++body b
def A (b : Bool) := [3]++toHead b++toRest b
def X (b : Bool) := first b++rest b

theorem length (b : Bool) : (A b).length=81 := by cases b <;> rfl

theorem grows : Sends suffix [2] suffix unitWord := by
  exact ⟨rfl,rfl⟩

theorem head' (b : Bool) : Sends (A' b) (units (digit b)) (X' b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem bulk' (b : Bool) : Sends (X' b) (units 5) (X' b) [2] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem A_eq (b : Bool) : A b=A' b++suffix := by
  simp only [A,A',List.append_assoc,toRest]

theorem X_eq (b : Bool) : X b=X' b++suffix := by
  rw [X,X',List.append_assoc,rest]

theorem head (b : Bool) : Sends (A b) (units (digit b)) (X b) [] := by
  rw [A_eq,X_eq]
  exact (head' b).thenRun (Sends.empty suffix)

theorem bulk (b : Bool) : Sends (X b) (units 5) (X b) unitWord := by
  rw [X_eq]
  exact (bulk' b).thenRun grows

theorem enter (b : Bool) : Sends (first b) left (Memory.pulse b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem leave (b : Bool) : Sends (Memory.pulse b) right (toHead b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

def controller (f : Bool → Tape) :=
  left ++ Memory.pair (fun b => convert (rest b) (toRest b ++ [3]) (f b)) ++ right

theorem adapt (b : Bool) (f : Bool → Tape) :
    Sends (X b) (controller f) ((A b).tail ++ [3]) (f b) := by
  have q := ((enter b).join
    (Memory.choose b (fun d => convert (rest d) (toRest d ++ [3]) (f d)))).join (leave b)
  rw [List.append_nil] at q
  have z := q.thenRun (realizes (rest b) (toRest b ++ [3]) (f b) (by cases b <;> rfl))
  change Sends (X b) (controller f) ((toHead b ++ toRest b) ++ [3]) (f b)
  rw [List.append_assoc]
  exact z

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Ages
