import Rule30.LampLagBoard

/-!
Identifying one decisive site from the initial row. This little
decision tree concerns only the comparison experiment. The physical
alarm and the clock never consult it.
-/
namespace Rule30.Quick.LampLag

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def first (X : Board) :=
  let y := moves X 8
  inv (low X) &&& both y &&& low (LampLag.moves y 8)

def last (X : Board) :=
  let y := moves X 8
  let z := moves y 8
  inv (LampLag.moves X 7 0) &&& both y &&& both z &&& inv (low z)

/-- On an enabled row, two short instructions followed by a low. -/
def triple (x : Nat) :=
  !mark x && high (Quick.next x) && mark (Quick.next (Quick.next x))

/-- First the wall returns to phase zero, then both register copies
are high twice, then the intended low transfer is absent. -/
def success (x : Nat) :=
  let y := Quick.next x
  let z := Quick.next y
  !(sweep x 7).testBit 0 && high y && high z && !mark z

def works (x : Nat) (i : Fin 4) := success (x ^^^ 2^i.val)

inductive Plan where
| choose (site : Fin 4)
| ask (bit : Nat) (yes no : Plan)

def Plan.result (x : Nat) : Plan → Fin 4
| .choose site => site
| .ask bit yes no => if x.testBit bit then result x yes else result x no

def Plan.depth : Plan → Nat
| .choose _ => 0
| .ask _ yes no => 1+max yes.depth no.depth

def Plan.width : Plan → Nat
| .choose _ => 0
| .ask bit yes no => max (bit+1) (max yes.width no.width)

def Plan.mask (X : Board) : Plan → Nat
| .choose i => last (change X i.val)
| .ask bit yes no => (X bit &&& mask X yes) ||| (inv (X bit) &&& mask X no)

/-- Site numbers in the tree are zero-based offsets from site one. -/
def plan : Plan :=
  .ask 3
    (.ask 2
      (.ask 4
        (.ask 6
          (.ask 5 (.choose 0) (.choose 1))
          (.ask 7 (.choose 2) (.choose 1)))
        (.ask 5 (.choose 2) (.ask 6 (.choose 0) (.choose 1))))
      (.choose 0))
    (.ask 5
      (.ask 2
        (.ask 4 (.ask 8 (.choose 0) (.choose 1)) (.choose 0))
        (.ask 11
          (.ask 7
            (.ask 8 (.choose 0) (.ask 9 (.choose 0) (.choose 1)))
            (.ask 6
              (.ask 10 (.choose 1) (.choose 3))
              (.ask 9 (.choose 3) (.choose 0))))
          (.ask 9
            (.ask 7 (.choose 0) (.ask 10 (.choose 3) (.choose 1)))
            (.ask 8
              (.ask 7 (.choose 0) (.choose 1))
              (.ask 12 (.choose 3) (.choose 1))))))
      (.choose 0))

theorem size : plan.depth=7 ∧ plan.width=13 := by decide +kernel

/-- The 524,288 lanes have no counterexample. -/
theorem check : first inputs &&& inv (plan.mask inputs)=0 := by decide +kernel

variable {X : Board} {x y j : Nat}

theorem Fits.first (p : Fits X x j 21) (h : j<lanes) :
    (LampLag.first X).testBit j=triple x := by
  have q : Fits (LampLag.moves X 8) (Quick.next x) j 13 := p.moves h
  have r : Fits (LampLag.moves (LampLag.moves X 8) 8) (Quick.next (Quick.next x)) j 5 := q.moves h
  simp only [LampLag.first,triple,Nat.testBit_and,invert h,p.low h (by decide),
    q.both (by decide),r.low h (by decide)]

theorem Fits.last (p : Fits X x j 21) (h : j<lanes) :
    (LampLag.last X).testBit j=success x := by
  have a : Fits (LampLag.moves X 7) (sweep x 7) j 14 := p.moves h
  have q : Fits (LampLag.moves X 8) (Quick.next x) j 13 := p.moves h
  have r : Fits (LampLag.moves (LampLag.moves X 8) 8) (Quick.next (Quick.next x)) j 5 := q.moves h
  simp only [LampLag.last,success,Nat.testBit_and,invert h,a 0 (by decide),
    q.both (by decide),r.both (by decide),r.low h (by decide)]

theorem Fits.mask (p : Fits X x j 21) (h : j<lanes) (d : Plan) (b : d.width≤21) :
    (d.mask X).testBit j=works x (d.result x) := by
  induction d with
  | choose i => exact (p.change h i.val).last h
  | ask bit yes no u v =>
    rw [Plan.width] at b
    rw [Plan.mask,Plan.result,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,
      invert h,p bit (by omega),u (by omega),v (by omega)]
    cases x.testBit bit <;> simp

theorem Plan.depends (p : Plan) (a : Agree x y p.width) : p.result x=p.result y := by
  induction p with
  | choose _ => rfl
  | ask bit yes no u v =>
    rw [Plan.width] at a
    rw [Plan.result,Plan.result,a bit (by omega),u (a.smaller (by omega)),
      v (a.smaller (by omega))]

theorem choose (a : Pace.Active x) (p : triple x=true) :
    works x (plan.result x)=true := by
  have q := fit a
  have h := Nat.mod_lt (x/2^2) (show 0<lanes by decide)
  have g := congrArg (fun n : Nat => n.testBit (x/2^2%lanes)) check
  dsimp only at g
  rw [Nat.testBit_and,q.first h,p,Bool.true_and,invert h,q.mask h plan
    (by rw [size.2];decide),Nat.zero_testBit,Bool.not_eq_false'] at g
  exact g

end Rule30.Quick.LampLag
