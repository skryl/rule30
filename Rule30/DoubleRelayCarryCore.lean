import Rule30.DoubleRelayPair

/-!
Two more commands after the unit/two-unit pair. At tick 128 the two
ordinary runs have identical A,B,C but different control bits. The
next command increments or decrements B, and the fourth command
uses B to decide the next debit of C.
-/
namespace Rule30.Double.Relay.Carry
open Rotor.Front.Pair.Compass
open Switch (Strip)

def third (a s : Bool) : State := ⟨13,-2*(s.toNat:Int),(Pair.finish a true s).c-1⟩
def fourth (a s u : Bool) : State :=
  ⟨12,(third a s).b-1,(third a s).c-(!s && u).toNat⟩

/-- Stationary decoder on the five command rows, including the
diagnostic comparisons. C uses the earlier four sites unchanged. -/
def amountB (x : Row) : Int :=
  if x 9 || (x 8 && x 27) then
    if x 17 || x 27 then (if x 75 then -3 else -1) else -2
  else 0

structure Reading (x : Row) (q : State) : Prop where
  b : amountB x=q.b
  c : Pair.amount x=q.c
  parity : x 18=q.q
  report : Report x q.tag

def input (a : Bool) := (Pair.input a <<< 128) ||| 0x9375f4b0c6ac674e88dcc156067ff7e2
def first (a : Bool) := power 64 (input a)
def second (a s : Bool) := advance 192 (first a) s
def returnWord (a s : Bool) := power 64 (second a s)
def finalWord (a s u : Bool) := advance 64 (returnWord a s) (s || u)

/-- The first debit always runs unmodified. s is the level applied
at the second gate. The fourth command uses the level u when the
third has returned B to zero. -/
def latched (x : Row) (s : Bool) := turn (run x 64) s
def routed (x : Row) (s : Bool) := run (latched x s) 64
def result (x : Row) (s u : Bool) := turn (routed x s) (s || u)

variable {x : Row} {a : Bool} {w : Nat} {q : State}

theorem pair (h : Strip x (-256) (input a)) : Strip x (-128) (Pair.input a) := by
  rw [show Pair.input a=input a >>> 128 by cases a <;> decide +kernel]
  exact drop h 128

theorem stage1 (h : Strip x (-256) (input a)) : Strip (run x 64) (-192) (first a) :=
  strip_after h 64

theorem stage2 (h : Strip x (-256) (input a)) (s : Bool) :
    Strip (latched x s) (-128) (second a s) := moved (m:=192) (stage1 h) s

theorem stage3 (h : Strip x (-256) (input a)) (s : Bool) :
    Strip (routed x s) (-64) (returnWord a s) := strip_after (stage2 h s) 64

theorem stage4 (h : Strip x (-256) (input a)) (s u : Bool) :
    Strip (result x s u) 0 (finalWord a s u) := moved (m:=64) (stage3 h s) (s || u)

private def bRead (w : Nat) : Int :=
  if w.testBit 9 || (w.testBit 8 && w.testBit 27) then
    if w.testBit 17 || w.testBit 27 then (if w.testBit 75 then -3 else -1) else -2
  else 0

private def Good (w : Nat) (q : State) :=
  bRead w=q.b ∧
  (if w.testBit 10 then (if w.testBit 11 ^^ w.testBit 56 then -1 else 1) *
    (if w.testBit 18 then 1 else 2) else 0 : Int)=q.c ∧
  w.testBit 18=q.q ∧ Guard.Match w q.tag

private theorem readB (h : Strip x 0 w) : amountB x=bRead w := by
  rw [amountB,bRead,show x 9=w.testBit 9 from h 9,show x 8=w.testBit 8 from h 8,
    show x 27=w.testBit 27 from h 27,show x 17=w.testBit 17 from h 17,
    show x 75=w.testBit 75 from h 75]

private theorem read (h : Strip x 0 w) (g : Good w q) : Reading x q := by
  refine ⟨(readB h).trans g.1,?_,(show x 18=w.testBit 18 from h 18).trans g.2.2.1,
    report_word h g.2.2.2⟩
  rw [Pair.amount,show x 10=w.testBit 10 from h 10,show x 11=w.testBit 11 from h 11,
    show x 56=w.testBit 56 from h 56,show x 18=w.testBit 18 from h 18]
  exact g.2.1

set_option maxRecDepth 6000

private theorem check (a s u : Bool) :
    Good (input a >>> 256) (Pair.initial a) ∧
    Good (first a >>> 192) (Pair.middle a true) ∧
    Good (second a s >>> 128) (Pair.finish a true s) ∧
    Good (returnWord a s >>> 64) (third a s) ∧
    Good (finalWord a s u) (fourth a s u) := by
  unfold Good Guard.Match
  decide +revert +kernel

theorem measure (h : Strip x (-256) (input a)) (s u : Bool) :
    Reading x (Pair.initial a) ∧ Reading (run x 64) (Pair.middle a true) ∧
    Reading (latched x s) (Pair.finish a true s) ∧ Reading (routed x s) (third a s) ∧
    Reading (result x s u) (fourth a s u) := by
  obtain ⟨p,q,r,b,c⟩ := check a s u
  exact ⟨read (drop h 256) p,read (drop (stage1 h) 192) q,
    read (drop (stage2 h s) 128) r,read (drop (stage3 h s) 64) b,read (stage4 h s u) c⟩

private theorem levels (a s : Bool) :
    (second a s).testBit 148=s ∧ (second a s).testBit 154=(!s) ∧
    (returnWord a s).testBit 73=s ∧ (H (returnWord a s)).testBit 72=(s || !a) ∧
    bRead (power 64 (second a s ^^^ 2^148) >>> 64)= -2*((!s).toNat:Int) ∧
    bRead (power 64 (second a s ^^^ 2^154) >>> 64)= -2*((!s).toNat:Int) := by
  decide +revert +kernel

/-- The two complementary control cells affect the *next* B, while
each leaves both present signed amounts untouched. -/
theorem route (h : Strip x (-256) (input a)) (s : Bool) :
    let y := latched x s
    let z := routed x s
    y 20=s ∧ y 26=(!s) ∧ z 9=s ∧ run z 1 9=(s || !a) ∧
    amountB z= -2*(s.toNat:Int) ∧
    ∀ j : Int, j=20 ∨ j=26 →
      amountB (Switch.flip y j)=amountB y ∧ Pair.amount (Switch.flip y j)=Pair.amount y ∧
      amountB (run (Switch.flip y j) 64)= -2*((!s).toNat:Int) := by
  have k := stage2 h s
  have d := stage3 h s
  obtain ⟨p,q,r,b,c,e⟩ := levels a s
  refine ⟨(k 148).trans p,(k 154).trans q,(d 73).trans r,((strip_after d 1) 72).trans b,
    (measure h s false).2.2.2.1.b,?_⟩
  intro j hj
  rcases hj with rfl|rfl
  · refine ⟨rfl,rfl,?_⟩
    have f : Strip (Switch.flip (latched x s) 20) (-128) (second a s ^^^ 2^148) :=
      flipped k 148
    exact (readB (drop (strip_after f 64) 64)).trans c
  refine ⟨rfl,rfl,?_⟩
  have f : Strip (Switch.flip (latched x s) 26) (-128) (second a s ^^^ 2^154) :=
    flipped k 154
  exact (readB (drop (strip_after f 64) 64)).trans e

/-- The unmodified time course of all four commands. -/
theorem ordinary (h : Strip x (-256) (input a)) :
    run x 1 9=true ∧ run x 65 9=a ∧ run x 128=latched x a ∧
    run x 192=routed x a ∧ run x 193 9=true ∧ run x 256=result x a true := by
  have g := Pair.control (pair h) true a
  have f := Relay.ordinary x
  rw [g.1] at f
  have b : run (run x 64) 1 9=a := by
    rw [← f,g.2.2.2.1]
    cases a <;> rfl
  have l : run x 128=latched x a := by
    rw [show 128=64+64 by decide,run_add,latched,← Relay.ordinary (run x 64),b]
  have m : run x 192=routed x a := by
    rw [show 192=128+64 by decide,run_add,l,routed]
  have u : run (routed x a) 1 9=true := (route h a).2.2.2.1.trans (by cases a <;> rfl)
  refine ⟨g.1,?_,l,m,?_,?_⟩
  · rw [show 65=64+1 by decide,run_add,b]
  · rw [show 193=192+1 by decide,run_add,m,u]
  rw [show 256=192+64 by decide,run_add,m,result,← Relay.ordinary (routed x a),u,Bool.or_true]

/-- A true second gate keeps B moving down. A false second gate
returns B to zero, re-enabling the test that debits C. -/
theorem feedback (h : Strip x (-256) (input a)) (s u : Bool) :
    let y := latched x s
    let z := routed x s
    let w := result x s u
    amountB y= -1 ∧ Pair.amount y=(a.toNat:Int)-s.toNat ∧
    amountB z=amountB y+(if y 26 then 1 else -1) ∧
    Pair.amount z=Pair.amount y-1 ∧ (enabled z=true ↔ s=false) ∧
    amountB w=amountB z-1 ∧ Pair.amount w=Pair.amount z-(!s && u).toNat := by
  obtain ⟨_,_,p,q,r⟩ := measure h s u
  have g := (route h s).2
  have e : marked (routed x s)=true ↔ (third a s).tag≠0 :=
    (marked.iff _).trans q.report.2
  dsimp only
  simp only [enabled,Bool.and_eq_true,Bool.not_eq_true',e,g.1,g.2.1,
    p.b,p.c,q.b,q.c,r.b,r.c]
  cases a <;> cases s <;> cases u <;> decide

end Rule30.Double.Relay.Carry
