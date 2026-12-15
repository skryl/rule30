import Rule30.CompassGrowthCounterRaceSolo

/-!
Finite modes of one external head. A credit arms it only if
idle at site 5. At each tenth tick it reads its own site.
On a discrepancy it pauses and returns, one site in twelve.
All other instructions while it is away can be ignored.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
open Chase (Action)

inductive Mode where
  | idle
  | scan (dial : Fin 143) (step : Fin 10)
  | hold (remain : Fin 419)
  | home (step : Fin 12)
  deriving DecidableEq, Repr

structure Head where
  place : Nat
  mode : Mode
  deriving DecidableEq, Repr

def dock : Head := ⟨0,.idle⟩
def here (h : Head) := decide (h.place=0)
def arm (h : Head) := if h.place=0 ∧ h.mode=.idle then ⟨0,.scan 0 1⟩ else h
def clear (h : Head) := if h.place=0 then dock else h

def command : Action → Head → Head
  | .credit,h => arm h
  | .reset,h => clear h
  | .start,h => h
  | .none,h => h

def amount (r : Fin 143) := 418-22*((r.val+12)%13)

def seek (x : Nat) (r : Fin 143) (v : Fin 10) : Head :=
  if v.val=9 then ⟨x+1,.scan (dial (r.val+1)) 0⟩
  else ⟨x,.scan r ⟨(v.val+1)%10,by omega⟩⟩

def gait (h : Head) (b : Bool) : Head :=
  match h.mode with
  | .idle => h
  | .scan r v =>
    if v.val=0 ∧ changed r b then
      ⟨h.place,.hold ⟨amount r-1,by unfold amount;omega⟩⟩
    else seek h.place r v
  | .hold v =>
    if v.val≤1 then ⟨h.place,.home 0⟩
    else ⟨h.place,.hold ⟨v.val-1,by omega⟩⟩
  | .home v =>
    ⟨if v.val=11 then h.place-1 else h.place,.home ⟨(v.val+1)%12,by omega⟩⟩

def next (h : Head) (z : Row) := gait h (z (site h.place))
def roam (h : Head) (z : Row) : Nat → Head
  | 0 => h
  | t+1 => next (roam h z t) (run z t)

theorem local_command (q : Action) (h : Head) (l : 0<h.place) :
    command q h=h := by cases q <;> simp [command,arm,clear,Nat.ne_of_gt l]

theorem speed (q : Action) (h : Head) (z : Row) :
    let k := next (command q h) z
    k.place≤h.place+1 ∧ h.place≤k.place+1 := by
  have l : (command q h).place=h.place := by
    cases q <;> simp [command,arm,clear,dock] <;> split <;> simp_all
  dsimp [next,gait]
  cases (command q h).mode <;> simp only [seek,l]
  all_goals repeat' first | omega | split | dsimp

theorem plus (h : Head) (z : Row) (u v : Nat) :
    roam h z (u+v)=roam (roam h z u) (run z u) v := by
  induction v with
  | zero => rfl
  | succ v ih => rw [←Nat.add_assoc,roam,roam,ih,run_add]

theorem idle (z : Row) (t : Nat) : roam dock z t=dock := by
  induction t with
  | zero => rfl
  | succ t ih => rw [roam,ih];rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
