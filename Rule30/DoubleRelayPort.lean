import Rule30.DoubleTapePentFlashRun
import Rule30.DoubleTapePentPeriod

/-!
A stationary packet holds a whole queue of up to three symbols.
The fixed rule list is 11, 01, ε, with any starting rotation.
A single varying packet bit distinguishes the two words 1 and 01.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay
open Two.Feedback

abbrev Phase := Fin 3
abbrev Word := List Bool

def phase (i : Nat) : Phase := ⟨i%3,by omega⟩
def rule (p : Phase) : Word := if p=0 then [true,true] else if p=1 then [false,true] else []
def source (a : Phase) : CTS.Program := ⟨3,by decide,fun j => rule (phase (a.val+j.val))⟩
def word (q : State) : Word :=
  [[],[true],[false,true],[true,false,true],[true,true]][q.val]!

def allowed (p : Phase) (q : State) :=
  decide (q.val≤2 ∨ p=1 ∧ q=4 ∨ p=2 ∧ q=3)

def action (p : Phase) (q : State) : State :=
  if p=0 then [0,4,1,0,0][q.val]! else
  if p=1 then [0,2,1,0,3][q.val]! else [0,0,1,2,1][q.val]!

def update (p : Phase) : Word → Word
  | [] => []
  | false::w => w
  | true::w => w++rule p

def control (a : Phase) (i : Nat) := phase (a.val+i)
def board (a : Phase) : Stream := fun i => table (action (control a i))
def config (a : Phase) (i : Nat) (q : State) : CTS.Config (source a) := ⟨phase i,word q⟩

theorem closed (p : Phase) (q : State) (h : allowed p q=true) :
    allowed (phase (p.val+1)) (action p q)=true ∧
    word (action p q)=update p (word q) := by
  decide +revert +kernel

theorem halted (a : Phase) (i : Nat) (q : State) :
    CTS.halted (config a i q) ↔ q=0 := by
  change word q=[] ↔ q=0
  decide +revert +kernel

theorem readback (q r : State) (p : word q=word r) : q=r := by decide +revert +kernel

theorem nextPhase (a : Phase) (i : Nat) :
    phase ((control a i).val+1)=control a (i+1) := by
  apply Fin.ext
  unfold control phase;dsimp;omega

theorem ordinary (a : Phase) (i : Nat) (q : State) (h : allowed (control a i) q=true)
    (u : ¬CTS.halted (config a i q)) :
    CTS.next (config a i q)=config a (i+1) (action (control a i) q) := by
  have v : phase (a.val+(phase i).val)=control a i := by
    apply Fin.ext;unfold control phase;dsimp;omega
  have e : phase ((phase i).val+1)=phase (i+1) := by
    apply Fin.ext;unfold phase;dsimp;omega
  have g : word q≠[] := u
  rw [config,config,(closed _ _ h).2,CTS.next]
  cases w : word q with
  | nil => contradiction
  | cons b bs =>
    rw [←e]
    cases b
    · rfl
    rw [update,←v]
    rfl

theorem fixed (a : Phase) : Stream.Repeats (board a) 0 3 := by
  refine ⟨by decide,?_⟩
  intro i _
  have g : control a (i+3)=control a i := by
    apply Fin.ext;unfold control phase;dsimp;omega
  rw [board,g];rfl

theorem cost (a : Phase) : Flash.Regular 10 (board a) := by
  intro i
  rw [board,table];exact Five.Device.cost_map _

theorem period (a : Phase) (i : Nat) : Stream.clock (board a) i=6566*i :=
  (cost a).clock i

def state (a : Phase) (s : State) (i : Nat) := Stream.state (board a) s i

theorem recur (a : Phase) (s : State) (i : Nat) :
    state a s (i+1)=action (control a i) (state a s i) := by
  rw [state,Stream.state,board,table_next];rfl

theorem valid (a : Phase) (s : State) (h : allowed a s=true) (i : Nat) :
    allowed (control a i) (state a s i)=true := by
  induction i with
  | zero =>
    have z : control a 0=a := Fin.ext (by unfold control phase;dsimp;omega)
    rw [z];exact h
  | succ i ih =>
    rw [recur,←nextPhase]
    exact (closed _ _ ih).1

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay
