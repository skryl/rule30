import Rule30.BranchRail

/-!
A binary choice between two integer predicates. The bit passed from
the previous stage activates one of two packet blocks. Equalities are
compiled by squaring. No choice is made when the seed is assembled.
-/
namespace Rule30.Branch
open BranchRail CountRail
open Weighted (Q Op pad cells)
open Polynomial (Expr Inputs)
open Square (Effect finish duration)

structure Test where
  ops : List Op
  score : Int
  nonneg : 0 ≤ score
  off : Effect ops 0 0 ops.length 0
  on : Effect ops 1 1 ops.length score

def signs (w : List Balance.Sign) (nonneg : 0 ≤ Balance.height w) : Test where
  ops := Balance.pass w
  score := Balance.height w
  nonneg := nonneg
  off := by
    have p := Square.pass_effect w 0
    rw [p.length]
    exact p
  on := by
    have p := Square.pass_effect w 1
    rw [p.length]
    exact p

def test (w : Inputs) (e : Expr) : Test where
  ops := Polynomial.square w e
  score := Polynomial.eval w e * Polynomial.eval w e
  nonneg := Polynomial.nonneg _
  off := by
    have p := Polynomial.square_ok w e 0
    rw [p.length]
    exact p
  on := by
    have p := Polynomial.square_ok w e 1
    rw [p.length]
    exact p

def pair (x y : Test) := Polynomial.A x.ops ++ y.ops
def count (x y : Test) := x.ops.length+2+y.ops.length
def select (x y : Test) (b : Bool) := if b then y.score else x.score

theorem selected (x y : Test) (b : Bool) :
    Effect (pair x y) (flag b) (flag b) (count x y) (select x y b) := by
  have s : Effect [0] 0 1 1 0 := by constructor <;> decide +kernel
  have r : Effect [0] 1 0 1 0 := by constructor <;> decide +kernel
  cases b with
  | false =>
    have p := ((s.thenDo x.on).thenDo r).thenDo y.off
    rw [show 1+x.ops.length+1=x.ops.length+2 by omega,Int.zero_add,Int.add_zero,Int.add_zero] at p
    exact p
  | true =>
    have p := ((r.thenDo x.off).thenDo s).thenDo y.on
    rw [show 1+x.ops.length+1=x.ops.length+2 by omega,Int.zero_add,Int.zero_add,Int.zero_add] at p
    exact p

def three (x y : Test) :=
  ((pair x y ++ pair x y) ++ pair x y) ++ [1,2,1]

def packets (x y : Test) := 3*(count x y+1)

theorem tripled (x y : Test) (b : Bool) :
    Effect (three x y) (flag b) 2 (packets x y) (3*select x y b) := by
  have merge : Effect [1,2,1] (flag b) 2 3 0 := by
    cases b <;> constructor <;> decide +kernel
  have p := selected x y b
  have z := ((p.thenDo p).thenDo p).thenDo merge
  rw [show count x y+count x y+count x y+3=packets x y by unfold packets; omega,
    show select x y b+select x y b+select x y b+0=3*select x y b by omega] at z
  exact z

def slot (x y : Test) := (18*packets x y+31)/32
def fill (x y : Test) := 32*slot x y-18*packets x y
def layout (x y : Test) := three x y ++ List.replicate (fill x y) pad

theorem arrival (x y : Test) (b : Bool) :
    finish (layout x y) (flag b) = 2 ∧
    cells (layout x y) = 326*packets x y + 20*fill x y ∧
    (beats (layout x y) (flag b) : Int) = 32*↑(slot x y) + 3*select x y b := by
  have p := tripled x y b
  obtain ⟨f,t,c⟩ := Square.append (three x y) (List.replicate (fill x y) pad) (flag b)
  obtain ⟨a,d,w⟩ := ZeroTest.waits (fill x y)
  rw [p.state,a] at f
  rw [p.state,d,ticks] at t
  rw [p.width,w] at c
  refine ⟨f,c,?_⟩
  have := p.time
  unfold fill slot at t
  unfold layout fill slot
  omega

def stage (x y : Test) : Stage where
  ops := layout x y
  slot := slot x y
  result := fun b => decide (select x y b ≠ 0)
  finish := fun b => (arrival x y b).1
  timing := by
    intro b
    have e := (arrival x y b).2.2
    have h : 0 ≤ select x y b := by
      unfold select
      split
      · exact y.nonneg
      · exact x.nonneg
    simp only [decide_eq_true_eq]
    split <;> omega

theorem action (x y : Test) (b : Bool) :
    (stage x y).result b = decide ((if b then y.score else x.score) ≠ 0) := rfl

/-- One conditional jump selects which equality to test. A failed
equality sets the bit to one. Both expressions are encoded in the row. -/
structure Cmd where
  zero : Expr
  one : Expr

def assemble (w : Inputs) (s : Cmd) := stage (test w s.zero) (test w s.one)

def step (w : Inputs) (b : Bool) (s : Cmd) :=
  decide (Polynomial.eval w (if b then s.one else s.zero) ≠ 0)

theorem step_ok (w : Inputs) (b : Bool) (s : Cmd) :
    (assemble w s).result b = step w b s := by
  cases b <;> simp [assemble,action,step,test,Polynomial.zero]

def value (w : Inputs) (cs : List Cmd) (b : Bool) := cs.foldl (step w) b

def compile (w : Inputs) (cs : List Cmd) := cs.map (assemble w)

theorem semantics (w : Inputs) (cs : List Cmd) (b : Bool) :
    answer (compile w cs) b = value w cs b := by
  induction cs generalizing b with
  | nil => rfl
  | cons s cs ih =>
    change answer (compile w cs) ((assemble w s).result b) = value w cs (step w b s)
    rw [step_ok,ih]

def seed (w : Inputs) (cs : List Cmd) (b : Bool) (v : List Channel.Token) :=
  BranchRail.seed (compile w cs) v b

/-- The prefix can be observed on this same row, regardless of the
unexecuted suffix and final continuation. -/
theorem checkpoint (w : Inputs) (u z : List Cmd) (b : Bool) (v : List Channel.Token) :
    let t := elapsed (compile w u)
    let j := movement (compile w u)
    run (seed w (u++z) b v) t (j+8) = value w u b := by
  dsimp only
  rw [seed,show compile w (u++z) = compile w u ++ compile w z from List.map_append,
    BranchRail.read,semantics]

theorem program (w : Inputs) (cs : List Cmd) (b : Bool) (v : List Channel.Token) :
    let t := elapsed (compile w cs)
    let j := movement (compile w cs)
    Channel.Ready (run (seed w cs b v) t) j (reg (flag (value w cs b))) v := by
  rw [← semantics]
  exact run_program _ _ _

theorem shape {w w' : Inputs} (same : Polynomial.lengths w = Polynomial.lengths w')
    (c : Cmd) :
    BranchRail.duration (assemble w c) = BranchRail.duration (assemble w' c) ∧
    shift (assemble w c) = shift (assemble w' c) := by
  have len (p : Expr) : (test w p).ops.length = (test w' p).ops.length := by
    rw [show (test w p).ops = Polynomial.square w p from rfl,
      show (test w' p).ops = Polynomial.square w' p from rfl,
      (Polynomial.square_ok w p 1).length,(Polynomial.square_ok w' p 1).length,
      Polynomial.size,Polynomial.size,same]
  have sameSlot : slot (test w c.zero) (test w c.one) = slot (test w' c.zero) (test w' c.one) := by
    unfold slot packets count
    rw [len,len]
  have sameCells : cells (assemble w c).ops = cells (assemble w' c).ops := by
    change cells (layout _ _) = cells (layout _ _)
    rw [(arrival _ _ false).2.1,(arrival _ _ false).2.1]
    unfold fill packets count
    rw [sameSlot,len,len]
  have time : BranchRail.duration (assemble w c) = BranchRail.duration (assemble w' c) :=
    congrArg Countdown.tick sameSlot
  exact ⟨time,by unfold shift room;rw [time,sameCells]⟩

theorem schedule {w w' : Inputs} (same : Polynomial.lengths w = Polynomial.lengths w')
    (cs : List Cmd) :
    elapsed (compile w cs) = elapsed (compile w' cs) ∧
    movement (compile w cs) = movement (compile w' cs) := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨t,j⟩ := shape same c
    unfold compile at ih ⊢
    simp only [List.map_cons,elapsed,movement,t,j,ih.1,ih.2,and_self]

end Rule30.Branch
