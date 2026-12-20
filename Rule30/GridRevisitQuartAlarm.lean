import Rule30.GridRevisitQuartStation
import Rule30.GridRevisitAlarm

/-!
A single final Holly table selects an arbitrary set of accepting
two-bit words. Its first cell enters the fixed spatial detector.
The western supply depends on the program and the selected set.
It is independent of every register value in the running orbit.
-/
namespace Rule30.Grid.Revisit.Quart.Finite
open HiddenTile
open Fir (view)
open Restart (Past Bits base)
open Register (detector)

abbrev Accept := State → Bool

def decode (v : Holly.Value) : State := [0,0,0,1,2,3,0,0][v.val]!
def verdict (f : Accept) : Holly.Map := fun i => if f (decode i) then 0 else 2
def terminal (n : Nat) (f : Accept) :=
  Holly.Home.turn (verdict f) (view (Turn.dock n) (Turn.port n))

def time : List Job → Nat
  | [] => 69537
  | a::rs => a.duration+time rs

def load (n : Nat) (f : Accept) : List Job → Row
  | [] => terminal n f
  | a::rs => a.load (load n f rs)

def eval (s : State) : List Job → State
  | [] => s
  | a::rs => eval (a.step s) rs

def legal (s : State) : List Job → Prop
  | [] => True
  | a::rs => a.legal s ∧ legal (a.step s) rs

variable {x : Row} {s : State} {rs : List Job} {n : Nat} {f : Accept}

private theorem head (f : Accept) (s : State) :
    0<Holly.width (Holly.entry (verdict f (entry s))) ∧
    (Holly.data (Holly.entry (verdict f (entry s)))).testBit 0=f s := by
  rw [verdict,(by decide : ∀s : State,decode (entry s)=s) s]
  cases f s <;> decide

theorem across (v : legal s rs) (h : At x s (load n f rs)) :
    Threshold.At (run x (time rs)) (f (eval s rs)) (view (Turn.dock n) (Turn.port n)) := by
  induction rs generalizing x s with
  | nil =>
    have q := Holly.Home.returned (f:=verdict f) (i:=entry s)
      (y:=view (Turn.dock n) (Turn.port n)) h
    have u := q.word 0 (head f s).1
    rw [(head f s).2,Int.natCast_zero,Int.add_zero] at u
    exact ⟨u.symm,q.base⟩
  | cons a rs ih =>
    rw [load] at h
    rw [eval,time,run_add]
    exact ih v.2 (h.advance v.1)

def Mounted (x : Row) (n : Nat) (s : State) (f : Accept) (rs : List Job) :=
  At (view x (Turn.port n)) s (load n f rs)

theorem Mounted.restored (h : Mounted x n s f rs) (v : legal s rs) :
    run x (time rs) (Turn.port n)=f (eval s rs) ∧
    ∀i, i<Turn.port n → run x (time rs) i=Turn.dock n i := by
  have q := across v h
  rw [Fir.view_run] at q
  constructor
  · simpa only [view,Int.add_zero] using q.bit
  intro i hi
  have z := q.west (i-Turn.port n) (by omega)
  rwa [view,view,show Turn.port n+(i-Turn.port n)=i by omega] at z

abbrev margin := Threshold.Finite.margin

theorem Mounted.alarm (h : Mounted x n s f rs) (v : legal s rs) (m : margin (time rs)≤n)
    (t : Nat) : detector.fires (run x t) ↔ t=Turn.report n (time rs) ∧ f (eval s rs)=true := by
  have q := h.restored v
  apply Turn.alarm _ (by unfold margin Threshold.Finite.margin at m;omega)
  rw [run_add,←q.1]
  exact Turn.docked q.2

def board (n : Nat) (s : State) (f : Accept) (rs : List Job) :=
  view (Holly.pack (load n f rs) (entry s)) (-(Turn.port n))

theorem ready (n : Nat) (s : State) (f : Accept) (rs : List Job) :
    Mounted (board n s f rs) n s f rs := by
  rw [Mounted,board,view_add,show -Turn.port n+Turn.port n=0 by omega]
  have zero (x : Row) : view x 0=x := by funext i;rw [view,Int.zero_add]
  rw [zero]
  exact initial _ _

theorem outer (n : Nat) (f : Accept) (v : legal s rs) :
    Past (board n s f rs) (base (Turn.extent n (time rs))) := by
  have g : Past (run (board n s f rs) (time rs)) (base (Turn.extent n 0)) := by
    intro i hi
    rw [((ready n s f rs).restored v).2 _ (by unfold base at hi;unfold Turn.port Buffer.center;omega)]
    exact Turn.lower n i hi
  rw [show base (Turn.extent n (time rs))=base (Turn.extent n 0)-4*↑(time rs) by
    unfold base Turn.extent;omega]
  exact Threshold.Finite.earlier g

def code (s : State) (f : Accept) (jobs : Bits → List Job) :=
  Restart.install (fun w => Turn.extent (margin (time (jobs w))) (time (jobs w)))
    (fun w => Turn.port (margin (time (jobs w)))+11)
    (fun w => board (margin (time (jobs w))) s f (jobs w))

theorem Mounted.copy {y : Row} (g : Mounted x n s f rs)
    (p : ∀i, i<Turn.port n+11 → y i=x i) : Mounted y n s f rs := by
  constructor
  · intro i hi
    rw [view,p _ (by omega)]
    exact g.1 i hi
  intro i hi
  have l := (by decide : ∀s : State,Holly.width (Holly.entry (entry s))≤11) s
  rw [view,p _ (by omega)]
  exact g.2 i hi

theorem installed (s : State) (f : Accept) (jobs : Bits → List Job) (w : Bits)
    (v : legal s (jobs w)) :
    Mounted ((code s f jobs).row w) (margin (time (jobs w))) s f (jobs w) := by
  let n := margin (time (jobs w))
  have p : ∀i, i<Turn.port n+11 → (code s f jobs).row w i=board n s f (jobs w) i :=
    Restart.installed
      (size:=fun u => Turn.extent (margin (time (jobs u))) (time (jobs u)))
      (endAt:=fun u => Turn.port (margin (time (jobs u)))+11)
      (row:=fun u => board (margin (time (jobs u))) s f (jobs u))
      (w:=w) (outer n f v)
  exact (ready n s f (jobs w)).copy p

theorem correct (s : State) (f : Accept) (jobs : Bits → List Job) (w : Bits)
    (v : legal s (jobs w)) (t : Nat) :
    detector.fires (run ((code s f jobs).row w) t) ↔
      t=Turn.report (margin (time (jobs w))) (time (jobs w)) ∧ f (eval s (jobs w))=true :=
  (installed s f jobs w v).alarm v (Nat.le_refl _) t

end Rule30.Grid.Revisit.Quart.Finite
