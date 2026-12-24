import Rule30.BobbinRelayRailTwinStageTurnGatedParitySweepMarkEqual

/-!
The primary reader is autonomous as an observer, with no input from the width guide.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

/-- A finite-state reader which never examines another probe or its own
coordinates. Travel and sweep end in a one-site-per-tick eastward ride. -/
inductive State where
  | wait
  | travel (p : Bool) (age : Fin 21)
  | sweep (p : Bool) (column : Fin 11)
  | ride

def sense (g : Bool → Bool → Bool) : Option Bool :=
  if g true false || g true true then some true
  else if g false false || g false true then some false else none

def stride (p : Bool) (d : Nat) : Int := if p ∧ d<7 then -2 else -3
def mode (p : Bool) (d : Nat) :=
  if h : d<21 then State.travel p ⟨d,h⟩ else State.sweep p (bounded 0)

def scan (p : Bool) (b : Fin 11) : Option Nat → Int × State
  | none => (-4,.sweep p (advance b))
  | some i => (1-↑i,.ride)

def control (s : State) (y : Row) (z : Int) : Int × State :=
  match s with
  | .wait =>
    match sense (Head.reads y z) with
    | none => (↑(Head.move y z),.wait)
    | some p => (stride p 0,mode p 1)
  | .travel p a => (stride p a.val,mode p (a.val+1))
  | .sweep p b => scan p b (inspect p b (fun i => y (z-↑(i%5))))
  | .ride => (1,.ride)

def reader (x : Row) : Nat → Int × State
  | 0 => (-951,.wait)
  | t+1 =>
    let old := reader x t
    let move := control old.2 (Rule30.run x t) old.1
    (old.1+move.1,move.2)

theorem nearby (s : State) (y w : Row) (z a : Int)
    (h : ∀i : Nat,i<14 → y (z+↑i)=w (a+↑i))
    (u : ∀i : Nat,i<5 → y (z-↑i)=w (a-↑i)) :
    control s y z=control s w a := by
  have t : Head.reads y z=Head.reads w a := funext fun p =>
    funext fun c => (Head.localRead h p c).1
  have g : (fun i : Nat => y (z-↑(i%5)))=(fun i : Nat => w (a-↑(i%5))) :=
    funext fun i => u (i%5) (by omega)
  cases s <;> simp only [control,t,g,(Head.localRead h false false).2]

theorem speed (s : State) (y : Row) (z : Int) :
    -4≤(control s y z).1 ∧ (control s y z).1≤4 := by
  cases s with
  | wait =>
    have e := Head.reach y z
    rw [control]
    cases sense (Head.reads y z) with
    | none => dsimp only;omega
    | some p => cases p <;> dsimp only <;> decide
  | travel p d =>
    rw [control]
    dsimp only
    unfold stride
    split <;> decide
  | sweep p b =>
    let f := fun i : Nat => y (z-↑(i%5))
    change -4≤(scan p b (inspect p b f)).1 ∧ (scan p b (inspect p b f)).1≤4
    cases e : inspect p b f with
    | none => rw [scan]; dsimp only; decide
    | some i =>
      have h := Sweep.range _ _ _ _ e
      simp only [scan]
      omega
  | ride => rw [control]; dsimp only; decide

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Sweep.Mark.Join
