import Rule30.DuetClock

/-!
Every deterministic finite automaton on four states, any input alphabet.
The input goes into the initial patch one transition at a time. On
acceptance a stationary pair reports exactly once for the first time
at a prescribed tick. On rejection the pair stays silent forever.
-/
namespace Rule30.Watched.Control.Motion.Duet.Sync

open Store FeedRail
open Twelve.Guard (deadline)

def machine (fs : List Map) (i : State) (z : Nat) (ops : List Instruction) :=
  full (prepare fs) (literal i z) ops

def ticks (n : Nat) := 150+3040*n
def pad (n : Nat) := distance (ticks n)
def position (n : Nat) := 60+1056*n+pad n

theorem site (f g : List Map) (i : State) (z : Nat) (ops : List Instruction) :
    let fs := f++g
    let s := machine fs i z ops
    let n := position fs.length
    let k := pad fs.length+1056*g.length
    let y := run s (ticks f.length)
    s (↑n+2)=first i ∧ s (↑n+25)=second i ∧
    y (↑k+4)=first (compute f i) ∧ y (↑k+36)=second (compute f i) := by
  let fs := f++g
  let r := rail (time (prepare fs)) (train ops probe)
  have a := cycle (prime i z).2 f g r
  have c : run (start (prepare fs) r (literal i z)) 150=
      start (tape fs) r (result init (literal i z)) := by
    rw [prepare,←init_size.2,part (prime i z).1]
  have b : position fs.length=origin (prepare fs) := by
    rw [origin,(prep _).1,(prep _).2];rfl
  have d : pad fs.length=distance (time (prepare fs)) := by rw [(prep _).2];rfl
  dsimp only
  rw [machine,full,load,b,d]
  refine ⟨?_,?_,?_⟩
  · rw [start,←shifts,shift,origin,show ∀ i j : Int,i+j-i=j by intros;omega]
    exact (operands i z).1
  · rw [start,←shifts,shift,origin,show ∀ i j : Int,i+j-i=j by intros;omega]
    exact (operands i z).2
  rw [moved,ticks,run_add,c]
  simp only [fs,shift,Int.natCast_add,Int.add_assoc,
    show ∀ i j : Int,i+j-i=j by intros;omega]
  exact a

theorem report (fs : List Map) (i : State) (z : Nat) (ops : List Instruction) :
    match verdict ops (first (compute fs i)) with
    | none => ¬alarm.eventually (machine fs i z ops)
    | some n => First (machine fs i z ops) (deadline (ticks fs.length)+(100*n+1)) := by
  obtain ⟨u,v⟩ := started fs i z
  rw [ticks,←(prep _).2]
  exact Motion.schedule u v.tag ops

/-- The entire far-left row has the same absolute phase for every
    program, even if the length, input or accepting states change. -/
theorem left (fs : List Map) (i : State) (z j : Nat) (ops : List Instruction)
    (hj : leftSize (ticks fs.length) ops≤j) :
    machine fs i z ops (-↑j)=Control.ground 0 j := by
  let m := prepare fs
  have d : time m=ticks fs.length := (prep _).2
  have t : time m%10=0 := by rw [d,ticks];omega
  have p := Motion.fixed (final_ground (time m) ops) m (by omega)
  have b : width m+186*(time m/2)+(distance (time m)+spanFor (time m) ops)=
      width m+distance (time m)+leftSize (ticks fs.length) ops := by
    unfold spanFor leftSize
    rw [←d]
    omega
  rw [b] at p
  rw [machine,full,load,start,←shifts]
  exact FeedRail.aligned p hj

theorem right (fs : List Map) (i : State) (z : Nat) (j : Int) (ops : List Instruction)
    (hj : ↑(position fs.length)+1+↑(literal i z).log2<j) :
    machine fs i z ops j=false := by
  have b : position fs.length=origin (prepare fs) := by
    rw [origin,(prep _).1,(prep _).2];rfl
  rw [b,origin] at hj
  rw [machine,full,load,start,←shifts,shift,build,if_neg (by omega)]
  exact short _ _ (by omega)

variable {α : Type}
def runDFA (δ : α → Map) (i : State) (w : List α) :=
  w.foldl (fun q a => δ a q) i

theorem trace (δ : α → Map) (w : List α) (i : State) :
    compute (w.map δ) i=runDFA δ i w := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => rw [List.map_cons,compute,ih];rfl

def input (δ : α → Map) (accept : State → Bool) (i : State) (w : List α) :=
  machine (select (w.map δ) accept) i 0 []

theorem decides (δ : α → Map) (accept : State → Bool) (i : State) (w : List α) :
    if accept (runDFA δ i w) then
      First (input δ accept i w) (deadline (ticks (w.length+1))+1)
    else ¬alarm.eventually (input δ accept i w) := by
  have t := report (select (w.map δ) accept) i 0 []
  have le : (select (w.map δ) accept).length=w.length+1 := by simp [select]
  rw [read,trace,le] at t
  cases e : accept (runDFA δ i w) <;> rw [e] at t <;> exact t

end Rule30.Watched.Control.Motion.Duet.Sync
