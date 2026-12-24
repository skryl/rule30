import Rule30.BobbinLogicTailPrimeEpochSwitchScanEndless
import Rule30.BobbinLogicTailPrimeEpochSwitchScanGrowth
import Rule30.BobbinLogicTailPrimeEpochSwitchScanReadout

/-! The same finite seeds as the endless relay operate the two-sweep
controller for all time and extend the occupied simultaneous word by
one pair every tick. -/

namespace Rule30.WriteChain.Scan.Relay.Seven

set_option maxHeartbeats 5000000

def stock : Word := fun i => (!alt i,alt i)
def startState : Cycle.State := (true,stock)
def state (c : Bool) := Cycle.machine c startState

theorem matching : program false true alt=Cycle.record startState := by
  funext i
  match i with
  | 0 | 1 | 2 => rfl
  | j+3 =>
    change (alt j,alt (j+1))=(!alt (j+1),alt (j+1))
    by_cases h : j%2=1
    · simp [alt,h,show (j+1)%2=0 by omega]
    simp [alt,h,show (j+1)%2=1 by omega]

theorem controller (c : Bool) : ports wave c 1 0=inlet c := by
  have e := fixed (program false true alt) 0 (seed false) c
  rw [sameSeed] at e
  exact e

theorem everyTick (c : Bool) (t : Nat) :
    word wave c 1 t=evolve (inlet c) (Cycle.record startState) t := by
  have e := whole (w:=wave) (follows _ _) c (by decide : 1≤1) 0 t
  rwa [Nat.zero_add,controller,programFromSeed,matching] at e

theorem atCycle (c : Bool) (t : Nat) :
    word wave c 1 (2*t)=Cycle.record (state c t) ∧
    rowWord wave c 1 (2*t)=simultaneous (Cycle.record (state c t)) ∧
    Cycle.observe wave c (2*t)=Cycle.digits (state c t) := by
  have e := everyTick c (2*t)
  rw [Cycle.run] at e
  have a := (flatten (w:=wave) (follows _ _) c 1 (2*t)).symm.trans (congrArg simultaneous e)
  exact ⟨e,a,Cycle.read (fun i _ => congrFun a i)⟩

theorem counting (t : Nat) : Cycle.low (state true t)=(3+t)%4 := by
  unfold state
  induction t with
  | zero => rfl
  | succ t ih => rw [Cycle.count,ih]; omega

theorem holding (t : Nat) : Cycle.digits (state false t)=(true,true,false) := by
  unfold state Cycle.digits
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨l,h⟩ := Prod.mk.inj ih
    have e := Cycle.updated false startState t
    dsimp only at e
    rw [e.1,l,e.2.1,Cycle.effect,h,e.1,l]
    rfl

theorem edgeStart (c : Bool) : Edge (rowWord wave c 1 0) 2 false := by
  constructor
  · cases c <;> rfl
  intro i hi
  unfold rowWord cell wave ordinary
  rw [run,exterior _ _ (Or.inl (by omega)),exterior _ _ (Or.inl (by omega))]
  rfl

theorem growing (c : Bool) (t : Nat) : Edge (rowWord wave c 1 t) (2+t) false :=
  (edgeStart c).forever (follows _ _) t

/-- Exact agreement on arbitrarily long prefixes recurs even though
the full simultaneous words are never equal at distinct ticks. -/
theorem deep (c : Bool) (n t : Nat) :
    let u := rowWord wave c 1 (t+4^n)
    let v := rowWord wave c 1 t
    Agree n u v ∧ ¬Agree (2+(t+4^n)+1) u v := by
  dsimp only
  constructor
  · rw [←compare (w:=wave) (v:=wave) (follows _ _) (follows _ _),everyTick,everyTick]
    exact cycle _ _ _ _
  exact (edgeStart c).changed (follows _ _) (Nat.lt_add_of_pos_right (Nat.pow_pos (by decide)))

end Rule30.WriteChain.Scan.Relay.Seven
