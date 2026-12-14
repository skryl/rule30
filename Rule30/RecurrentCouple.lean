import Rule30.RecurrentRereadGates

/-!
A two-cell contact. Both stored cells reach a new pair through
literal gates. The nonlinear result at tick 24 can be inverted
independently of either write in the two pairs.
-/
namespace Rule30.Recurrent.Couple
open Rule30.Packet Plan.Packed Routing Routing.Op Stride

abbrev Pair := Bool × Bool
def quiet : Pair := (false,false)
def both (x e : Pair) : Pair := (x.1 ^^ e.1,x.2 ^^ e.2)
def law (x : Pair) := (!x.1 && x.2)
def source (g : Bool) : Pair := (g,!g)
def logic (g : Bool) (e h : Pair) (r : Bool) :=
  law (both (both (source g) e) h) ^^ r

def label (g : Bool) : Phase := if g then 7 else 3

def pair (x : Row) (j : Int) : Pair := (x j,x (j+1))
def mark (x : Row) (j : Int) (e : Pair) :=
  Dual.mark (Dual.mark x j e.1) (j+1) e.2
def flip (z j : Nat) (e : Pair) := Dual.flip (Dual.flip z j e.1) (j+1) e.2

def first (x : Row) (e : Pair) := mark (run x 3) 72 e
def copy (x : Row) (e h : Pair) := mark (run (first x e) 4) 70 h
def emit (x : Row) (e h : Pair) (r : Bool) := Dual.mark (run (copy x e h) 17) 62 r
def settled (x : Row) (e h : Pair) (r : Bool) : Row :=
  fun i => run (emit x e h r) 392 (i-192)

theorem unchanged (x : Row) (j : Int) : mark x j quiet = x := rfl

theorem outside (x : Row) (j i : Int) (e : Pair) (lo : i < j) : mark x j e i = x i := by
  obtain ⟨a,b⟩ := e
  cases a <;> cases b <;> simp [mark,Dual.mark,toggle,show i ≠ j by omega,
    show i ≠ j+1 by omega]

theorem sample (x : Row) (j : Int) (e : Pair) :
    pair (mark x j e) j = both (pair x j) e := by
  obtain ⟨a,b⟩ := e
  cases a <;> cases b <;> simp [pair,mark,Dual.mark,toggle,both] <;> omega

theorem marked {x : Row} {i : Int} {n z : Nat} (u : Has x i n z) (j : Nat) (e : Pair) :
    Has (mark x (i+j) e) i n (flip z j e) := by
  have a := Dual.mark_bit (Dual.mark_bit u j e.1) (j+1) e.2
  rw [show i+↑(j+1)=i+j+1 by omega] at a
  exact a

def packed (g : Bool) := join 1 608 (prior 32) (word (label g))
def initial (g : Bool) (e : Pair) := flip (evolve (packed g) 3) 677 e
def copied (g : Bool) (e h : Pair) := flip (evolve (initial g e) 4) 671 h
def sent (g : Bool) (e h : Pair) (r : Bool) :=
  Dual.flip (evolve (copied g e h) 17) 646 r

private def bits (z j : Nat) : Pair := (z.testBit j,z.testBit (j+1))

private theorem table (g : Bool) (e : Pair) :
    let z := evolve (packed g) 2
    let p := both (source g) e
    let v := evolve (initial g e) 3
    bits z 677 = (true,false) ∧ bits z 679 = (!g,false) ∧
    bits (evolve (packed g) 3) 677 = source g ∧
    bits v 671 = (true,!(p.1 || p.2)) ∧ bits v 673 = (!p.1,p.2) ∧
    bits (evolve (initial g e) 4) 671 = p := by
  obtain ⟨a,b⟩ := e
  decide +revert +kernel

variable {x : Row} {g : Bool}

theorem full (a : Ready x (label g)) : Has x (-608) 710 (packed g) :=
  (before a.base 32 (by decide)).append a.data

theorem entered (a : Ready x (label g)) (e : Pair) :
    Has (first x e) (-605) 704 (initial g e) :=
  marked ((full a).after (m:=704) 3 (by decide)) 677 e

theorem relayed (a : Ready x (label g)) (e h : Pair) :
    Has (copy x e h) (-601) 696 (copied g e h) :=
  marked ((entered a e).after (m:=696) 4 (by decide)) 671 h

theorem preloads (a : Ready x (label g)) :
    pair (run x 2) 71 = (true,false) ∧ pair (run x 2) 73 = (!g,false) := by
  have u := (full a).after (m:=706) 2 (by decide)
  have q := table g quiet
  simp only [bits,u 677 (by decide),u 678 (by decide),u 679 (by decide),u 680 (by decide)] at q
  exact ⟨q.1,q.2.1⟩

theorem written (a : Ready x (label g)) (e : Pair) :
    pair (first x e) 72 = both (source g) e := by
  have u := (full a).after (m:=704) 3 (by decide)
  have q := (table g e).2.2.1
  simp only [bits,u 677 (by decide),u 678 (by decide)] at q
  rw [first,sample]
  exact congrArg (both · e) q

theorem branch (a : Ready x (label g)) (e : Pair) :
    let p := pair (first x e) 72
    let z := run (first x e) 3
    pair z 69 = (true,!(p.1 || p.2)) ∧ pair z 71 = (!p.1,p.2) := by
  have u := (entered a e).after (m:=698) 3 (by decide)
  have q := (table g e).2.2.2
  simp only [bits,u 671 (by decide),u 672 (by decide),u 673 (by decide),u 674 (by decide)] at q
  dsimp only
  rw [written a]
  exact ⟨q.1,q.2.1⟩

theorem copied_pair (a : Ready x (label g)) (e h : Pair) :
    pair (copy x e h) 70 = both (pair (first x e) 72) h := by
  have u := (entered a e).after (m:=696) 4 (by decide)
  have q := (table g e).2.2.2.2.2
  simp only [bits,u 671 (by decide),u 672 (by decide)] at q
  rw [copy,sample,written a]
  exact congrArg (both · h) q

theorem raw_result (a : Ready x (label g)) (e h : Pair) (r : Bool) :
    logic g e h r = (law (pair (copy x e h) 70) ^^ r) := by
  rw [copied_pair a,written a,logic]

theorem natural (g : Bool) : logic g quiet quiet false = !g := by cases g <;> rfl

end Rule30.Recurrent.Couple
