import Rule30.BobbinRelayRailTwinStageFiveBreak

/-!
Two positive-time records share both width and duration. The first
advances through four states while concealing an operand in the phase.
The other reads the generated bit immediately before its branch.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five.Break
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

def start (s : Tape) := (launch false).load s
def hold (v : Bool) (s : Tape) := (prepare 0 v).load ((ready 0).load s)
def check (s : Tape) := (output 0).load (branchRest s)
def turn (v : Bool) (a : State) := second (first v a)
def next (a : State) := (Op.branch (out a)).eval (payload a)
def phase (a : State) := (code a).testBit 3

variable {x s : Tape} {n : Nat} {a : State} {v : Bool}

theorem boot (hn : 2≤n) (d : drop x (n+1)=start s) :
    Holds (steps x 2) (n+3) (init (x n)) ∧ drop (steps x 2) (n+7)=s := by
  have w : Window x n 1 (x n).toNat.testBit := by
    intro i hi
    rw [show i=0 by omega,Nat.add_zero]
    cases x n <;> rfl
  exact Gate.run (launch_ok (x n)) hn w d

theorem waitStep (hn : 2≤n) (h : Holds x n a) (ha : a≠1)
    (d : drop x (n+4)=hold v s) :
    Holds (steps x 23) (n+35) (turn v a) ∧ drop (steps x 23) (n+39)=s := by
  have e (a : State) (v : Bool) : a≠1 → first v a≠1 := by decide +revert +kernel
  obtain ⟨u,t⟩ := Gate.run (prepare_ok a v ha) (s:=(ready 0).load s) hn h d
  have z := Gate.run (ready_ok _ (e a v ha)) (by omega) u t
  rw [←steps_add] at z
  exact z

theorem advance (hn : 2≤n) (h : Holds x n a) (d : drop x (n+4)=check s) :
    Holds (steps x 15) (n+23) (payload a) ∧ steps x 15 (n+27)=out a ∧
    drop (steps x 15) (n+28)=branchRest s := by
  obtain ⟨w,t⟩ := Gate.run (output_ok a) (s:=branchRest s) hn h d
  have l (a : State) (i : Fin 4) : (output a).right.testBit i.val=(code (payload a)).testBit i.val :=
    by decide +revert +kernel
  have z (a : State) : (output a).right.testBit 4=out a := by decide +revert +kernel
  exact ⟨fun i hi => (w i (by change i<5;omega)).trans (l a ⟨i,hi⟩),
    (w 4 (by change 4<5;decide)).trans (z a),t⟩

theorem response (hn : 2≤n) (h : Holds x n a) (d : drop x (n+4)=check s) :
    Holds (steps x 23) (n+35) (next a) ∧ drop (steps x 23) (n+39)=s := by
  obtain ⟨u,b,z⟩ := advance hn h d
  have q := Five.branch (n:=n+23) (by omega) u z
  rw [show n+23+4=n+27 by omega,b,←steps_add] at q
  exact q

theorem stateBit (h : Holds x n a) : x (n+3)=phase a := h 3 (by decide)

theorem pass (hn : 2≤n) (h : Holds x n a) (ha : a≠1)
    (d : drop x (n+4)=hold true s) :
    Holds (steps x 23) (n+35) (turn true a) ∧
    steps x 23 (n+38)=(!phase a) ∧ drop (steps x 23) (n+39)=s := by
  obtain ⟨u,t⟩ := waitStep hn h ha d
  have l (a : State) : a≠1 → phase (turn true a)=(!phase a) := by decide +revert +kernel
  exact ⟨u,(stateBit u).trans (l _ ha),t⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five.Break
