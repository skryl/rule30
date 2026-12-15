import Rule30.TwoMachine
import Rule30.DoubleLiveRouteRead

/-!
A family of ordinary two-counter programs. Each successful pair of
decrements advances the finite control. The last two instructions
select one of three independently programmed exits. Acceptance uses
one fixed literal word for every phase table, initial phase and input.
-/
namespace Rule30.Two.Program
open Double.Live
open Double.Live.Route (trainX trainY alarm)

/-- Use a finite Q for finite control. The transition can have
arbitrary transients and cycles. -/
structure Table (Q : Type) where
  next : Q → Q
  accept : Q → Ordering → Bool

inductive PC (Q : Type) where
  | x (q : Q)
  | y (q : Q)
  | check (q : Q)
  | growX
  | growY
  | stop
  deriving DecidableEq, Repr

variable {Q : Type}

def program (p : Table Q) : PC Q → Instr (PC Q)
  | .x q => .decX (.y q) (.check q)
  | .y q => .decY (.x (p.next q)) (if p.accept q .gt then .stop else .growY)
  | .check q => .decY (if p.accept q .lt then .stop else .growX)
                      (if p.accept q .eq then .stop else .growX)
  | .growX => .incX .growX
  | .growY => .incY .growY
  | .stop => .halt

def mask (p : Table Q) (q : Q) : Route.Program :=
  fun n => p.accept (iterateSource p.next q n)

/-- X, including the control, is generated without consulting Y.
Y is generated independently of both X and the program. -/
def Ready (p : Table Q) (q : Q) (i j : Nat) (z : Row) :=
  Fits z (trainX (mask p q) i) (trainY j)

variable {p : Table Q} {q : Q} {i j : Nat} {z : Row}

theorem Ready.fires (h : Ready p q i j z) (t : Nat) :
    alarm.fires (run z t) ↔ t=Route.date i j ∧ mask p q (min i j) (compare i j)=true :=
  Route.report _ _ _ _ h

theorem Ready.quiet (h : Ready p q i j z) {t : Nat} (l : t<59) :
    ¬alarm.fires (run z t) := by
  rw [h.fires,Route.date];omega

/-- A full pair restores the entire left layout, deleting exactly
one unit of each register and advancing the control in the same row. -/
theorem reset (h : Ready p q (i+1) (j+1) z) :
    Ready p (p.next q) i j (run z 576) ∧
    ∀ t<576, ¬alarm.fires (run z t) := by
  have e (n : Nat) : (9+n)/9=n/9+1 := by omega
  have f (n : Nat) : (9+n)%9=n%9 := by omega
  have g (a b : Nat) : unary (a+1) (b+1)=unary a b := by simp [unary]
  have a : drop (trainX (mask p q) (i+1)) 9=trainX (mask p (p.next q)) i := by
    funext k
    simp only [drop,trainX,mask,e,f,g,iterateSource]
  have b : drop (trainY (j+1)) 9=trainY j := by
    funext k
    simp only [drop,trainY,e,f,g]
  have c := Fits.after h 9
  rw [a,b] at c
  refine ⟨c,?_⟩
  intro t l
  rw [h.fires,Route.date];omega

theorem Ready.lt (h : Ready p q 0 (j+1) z) (t : Nat) :
    alarm.fires (run z t) ↔ t=59 ∧ p.accept q .lt=true := by
  rw [h.fires,Route.date,Nat.min_eq_left (by omega),
    Nat.compare_eq_lt.mpr (by omega)]
  rfl

theorem Ready.eq (h : Ready p q 0 0 z) (t : Nat) :
    alarm.fires (run z t) ↔ t=251 ∧ p.accept q .eq=true := by
  rw [h.fires];rfl

theorem Ready.gt (h : Ready p q (i+1) 0 z) (t : Nat) :
    alarm.fires (run z t) ↔ t=443 ∧ p.accept q .gt=true := by
  rw [h.fires,Route.date,Nat.min_eq_right (by omega),
    Nat.compare_eq_gt.mpr (by omega)]
  rfl

/-- All these readings come from the same bounded neighbourhood.
The last control bit arrives at site zero at tick 569. -/
theorem Ready.taps (h : Ready p q i j z) :
    run z 121 0=decide (i=0) ∧ run z 59 0=decide (j=0) ∧
    run z 185 0=(!p.accept q .lt) ∧ run z 377 0=(!p.accept q .eq) ∧
    run z 569 0=(!p.accept q .gt) := by
  have b (k : Nat) := (Fits.emit h (64*k+57)).trans (level_b _ _ k)
  have c := (Fits.emit h (64*0+59)).trans (level_c _ _ 0)
  have t (n : Nat) : (!decide (1≤n))=decide (n=0) := by
    cases n <;> simp
  have a : unary i 0=true := decide_eq_true (Nat.zero_le _)
  refine ⟨(b 1).trans (t i),c.trans (t j),(b 2).trans ?_,(b 5).trans ?_,(b 8).trans ?_⟩
  all_goals
    change (!(unary i 0 && _))=_
    rw [a,Bool.true_and]
    rfl

/-- Two sites beyond the origin of the second instruction, the raw
Y zero flag is present before even the earliest possible halt. -/
theorem Ready.yzero (h : Ready p q i j z) : run z 57 (-2)=decide (j=0) := by
  have a := Fits.west_at h 57 2
  have e := (Fits.emit h 59).symm.trans h.taps.2.1
  have f : level (trainX (mask p q) i) (trainY j) 57=false := by
    rw [show (57:Nat)=64*0+57 from rfl,level_b]
    change (!unary i 0)=false
    simp [unary]
  have g : level (trainX (mask p q) i) (trainY j) 58=true :=
    level_high _ _ (by decide) (by decide)
  refine a.trans ?_
  simp only [west,show (57:Nat)+1=58 from rfl,show (58:Nat)+1=59 from rfl,e,f,g]
  cases decide (j=0) <;> rfl

theorem Ready.xzero (h : Ready p q i j z) : z (-121)=decide (i=0) := by
  have e := (Route.raw h).2.2.1
  have a : trainX (mask p q) i 0=true := decide_eq_true (Nat.zero_le _)
  rw [e,a,Bool.true_or,Bool.xor_true]
  change (!decide (1≤i))=decide (i=0)
  cases i <;> simp

end Rule30.Two.Program
