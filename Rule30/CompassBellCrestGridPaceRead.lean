import Rule30.CompassBellCrestGridPaceActive

/-!
The inert suffix does not enter any operand projection.
The two defects use only the two independent counts and height.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Pace.Job
open Pulse (Word)

theorem preserves (a : Job) : groups a.seed=groups a.input.seed := by
  have n (k : Nat) (u : Word) := silentTokens k N u (fun _ => rfl)
  have v (k : Nat) (u : Word) := silentTokens k V u (fun _ => rfl)
  have w (k : Nat) (u : Word) := silentTokens k W u (fun _ => rfl)
  have r (k : Nat) : groups (copies X k)=[] := by
    rw [←List.append_nil (copies X k),silentTokens k X _ (fun _ => rfl)];rfl
  have b (u : Word) : groups (body [true]++u)=groups u := by
    change groups ((P++[])++u)=groups u
    rw [List.append_nil,(tokenGroups _).2.2.2.2]
  rw [readSeed,seed]
  simp only [Input.seed,tape,unroll,List.append_assoc,groupsC,groupsU,groupsD,groupsG,n,v,w,
    b,r,List.append_nil]

theorem counts (a : Job) : height a.seed=a.input.h ∧ leftCount a.seed=a.input.m ∧
    rightCount a.seed=a.input.n := by
  rw [height,leftCount,rightCount,a.preserves]
  exact ⟨heightCorrect _,leftCorrect _,rightCorrect _⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Split.Grid.Pace.Job

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Pace
open Bell.Crest.Scan.Split (height)
open Bell.Crest.Scan.Split.Grid (leftCount rightCount)
open Bell.Crest.Scan.Split.Grid.Pace (Job port)

def first (a : Job) := port a.input.h a.input.n
def second (a : Job) := port a.input.h a.input.m
def layout (a : Job) := Compare.board .gt (first a) (second a)
def code := panel .gt (fun w => port (height w) (rightCount w))
  (fun w => port (height w) (leftCount w))

theorem position (a : Job) : code.row a.seed=layout a := by
  rw [code,Compare.installed,a.counts.1,a.counts.2.1,a.counts.2.2];rfl

theorem identity {a b : Job} (e : first a=first b) (g : second a=second b) : a=b := by
  have u : a.input.h=b.input.h := by
    have q := a.input.right
    have p := b.input.right
    unfold first port at e
    by_cases l : a.input.h<b.input.h
    · have := Split.ordered l;omega
    by_cases k : b.input.h<a.input.h
    · have := Split.ordered k;omega
    omega
  have r : a.input=b.input := by
    unfold first port at e
    unfold second port at g
    rw [u] at e g
    have m : a.input.m=b.input.m := by omega
    have n : a.input.n=b.input.n := by omega
    cases a with
    | mk x _ =>
      cases b with
      | mk y _ =>
        cases x;cases y
        simp_all
  cases a;cases b;simp_all

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Pace
