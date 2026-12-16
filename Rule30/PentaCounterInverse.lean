import Rule30.PentaCounterProgram

/-! In a positive counter every letter of the predecessor has its own
complete inverse scan. On zero the two single L scans meet in state
one and the side markers restore one L each. -/
namespace Rule30.Penta.Counter
set_option Elab.async false
open Letter Symbol Rule
variable {Q : Type} {p : Program Q} {i : Q} {r : Bool}

def Testing (p : Program Q) (i : Q) (r : Bool) :=
  ∀ c, rule p (current i r c) = test i r c

theorem Testing.l (h : Testing p i r) (b : Bool) :
    Scan (controller p) (!b) b [current i r (.value b L)] (!b) [] :=
  fixedScan (h _)

theorem Testing.rgt (h : Testing p i r) (b : Bool) :
    Scan (controller p) (!b) (!b) [current i r (.value b R)] b [] :=
  fixedScan (h _)

theorem Testing.u (h : Testing p i r) (b q : Bool) :
    Scan (controller p) (!b) q [current i r (.value b U)] q
      [pending i r (.value b (if q then R else L))] :=
  freeScan (h (.value b U)) q

theorem Testing.v (h : Testing p i r) (b q : Bool) :
    Scan (controller p) (!b) q [current i r (.value b V)] q
      [pending i r (.value b (if q then V else U))] :=
  freeScan (h (.value b V)) q

theorem Testing.letter (h : Testing p i r) (b : Bool) (d : Letter) :
    Scan (controller p) (!b) false (run (current i r) b (expand b d)) false
      [pending i r (.value b d)] := by
  cases b <;> cases d
  · exact h.u false false
  · exact ((h.l false).append (h.u false true)).append (h.rgt false)
  · exact h.v false false
  · exact ((h.l false).append (h.v false true)).append (h.rgt false)
  · exact h.u true false
  · exact ((h.rgt true).append (h.u true true)).append (h.l true)
  · exact h.v true false
  · exact ((h.rgt true).append (h.v true true)).append (h.l true)

theorem Testing.decode (h : Testing p i r) (b : Bool) (w : List Letter) :
    Scan (controller p) (!b) false (run (current i r) b (w.flatMap (expand b))) false
      (run (pending i r) b w) := by
  induction w with
  | nil => exact .nil _
  | cons d w ih =>
    rw [List.flatMap_cons,run.append]
    exact (h.letter b d).append ih

theorem Testing.positive (h : Testing p i r) (b : Bool) (n : Nat) :
    Scan (controller p) (!b) false (wing (current i r) b (n+1)) false
      (wing (pending i r) b n) :=
  h.decode b (numeral b n)

def zero (n : Nat) := decide (n=0)

def fore (i : Q) (r : Bool) (n : Nat) :=
  wing (current i r) false n ++ [current i r .left,current i r .mid]

def aft (i : Q) (r : Bool) (n : Nat) :=
  current i r .right :: wing (current i r) true n

def changed (i : Q) (r b : Bool) (n : Nat) := wing (pending i r) b (n-1)

theorem Testing.front (h : Testing p i r) (n : Nat) :
    Scan (controller p) true false (fore i r n) (zero n)
      (changed i r false n ++ [answer i (zero n)]) := by
  have m (q : Bool) : Scan (controller p) true q [current i r .mid] q [answer i q] :=
    freeScan (h .mid) q
  have l (q : Bool) : Scan (controller p) true q [current i r .left] q
      (restore i r false q) := freeScan (h .left) q
  cases n with
  | zero => exact (h.l false).append ((l true).append (m true))
  | succ n => exact (h.positive false n).append ((l false).append (m false))

theorem Testing.back (h : Testing p i r) (n : Nat) :
    Scan (controller p) false (zero n) (aft i r n) false (changed i r true n) := by
  have s (q : Bool) : Scan (controller p) false q [current i r .right] q
      (restore i r true q) := freeScan (h .right) q
  cases n with
  | zero => exact (s true).append (h.l true)
  | succ n => exact (s false).append (h.positive true n)

theorem split (i : Q) (r : Bool) (n : Nat) :
    block (current i r) n = fore i r n ++ aft i r n := by
  simp only [block,fore,aft,middle,List.append_assoc,List.cons_append,List.nil_append]

end Rule30.Penta.Counter
