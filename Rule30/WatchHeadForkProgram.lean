import Rule30.WatchHeadForkUse

/-! Compose arbitrarily many comparison stages. Each consumes a
literal control produced by the preceding one. The layout depends on
instructions and data, never on a predicted branch verdict. -/
namespace Rule30.HeadFork
open Packet Plan.Packed Ruler HeadChip
open HeadLift (beat drive Rail Quiet)
open Quad.Glider.Courier (Below pull paste)

abbrev Script := List Stage

def span : Script → Nat
  | [] => 0
  | a::as => 962*a.jobs.length+4+span as

def duration : Script → Nat
  | [] => 0
  | a::as => a.time+1+duration as

def valid (q : Bool) : Script → Prop
  | [] => True
  | a::as => a.valid q ∧ valid (a.result q) as

def output (q : Bool) : Script → Bool
  | [] => q
  | a::as => output (a.result q) as

def arrange (j : Int) (y : Row) : Script → Row
  | [] => y
  | a::as => a.place j (arrange (a.exit j) y as)

def final (j : Int) (us : Program) : Row :=
  fun k => read (load us blank) 8 (j-1-k).toNat

def layout (j : Int) (as : Script) (us : Program) :=
  arrange j (final (j-↑(span as)) us) as

def Running (x : Row) (j : Int) (q : Bool) (as : Script) (us : Program) :=
  Entry x j q (layout j as us)

variable {x y : Row} {j : Int} {q : Bool} {a : Stage} {as : Script} {us : Program}

theorem finalDeck (j : Int) (us : Program) : Deck (final j us) j 8 (load us blank) := by
  apply read_deck
  intro i
  rw [final,show (j-1-(j-1-↑i)).toNat=i by omega]

theorem exit_at (a : Stage) (j : Int) (as : Script) :
    j-↑(span (a::as))=a.exit j-↑(span as) := by
  unfold Stage.exit Stage.start
  rw [span]
  omega

theorem layout_step (a : Stage) (j : Int) (as : Script) (us : Program) :
    layout j (a::as) us=a.place j (layout (a.exit j) as us) := by
  rw [layout,exit_at,arrange,layout]

theorem socket (j : Int) (as : Script) (us : Program) : Socket (layout j as us) j := by
  cases as with
  | cons a as => rw [layout_step];exact a.socket _ _
  | nil =>
    rw [layout,span,Int.natCast_zero,Int.sub_zero,arrange]
    have w := HeadGauge.trim (finalDeck j us)
    have h : Has (final j us) (j-6) 6 (HeadGauge.front 8 >>> 2) := by
      intro i l
      rw [Nat.testBit_shiftRight,w _ (by omega)]
      congr 1
      omega
    exact h.replace (Nat.le_refl _) (by decide +kernel)

theorem Running.entry (h : Running x j q (a::as) us) :
    Entry x j q (a.place j (layout (a.exit j) as us)) := by
  rwa [←layout_step]

theorem Running.next (h : Running x j q (a::as) us) (g : a.valid q) :
    Running (frame x (a.time+1)) (a.exit j) (a.result q) as us := step h.entry g

theorem Running.after (h : Running x j q as us) (g : valid q as) :
    Live (frame x (duration as)) (j-↑(span as)) (output q as) (load us blank) := by
  induction as generalizing j x q with
  | nil =>
    rw [Running,layout,span,Int.natCast_zero,Int.sub_zero,arrange] at h
    rw [duration,origin,span,Int.natCast_zero,Int.sub_zero,output]
    exact h.launch (finalDeck j us)
  | cons a as ih =>
    rw [valid] at g
    rw [duration,add,exit_at,output]
    exact ih (h.next g.1) g.2

theorem Running.residue (h : Running x j q (a::as) us) (g : a.valid q) (r : Nat)
    (l : r≤a.due q) :
    let k := a.start j
    let t := a.time+15*r
    let p := decide (r%2=1)
    let z := decide (r=a.due q)
    frame x t (k-6)=p ∧ unit z (frame x (t+1)) (a.exit j) ∧
    frame x (t+5) (k-9)=p ∧ frame x (t+5) (k-7)=(p || !z) ∧
    frame x (t+6) (k-9)=(!p && !z) :=
  continued h.entry g (socket _ _ _) r l

theorem Running.branch (h : Running x j q (a::as) us) (g : a.valid q)
    (v : Bool) (r : valid v as) :
    let y := alter (frame x (a.time+1)) (a.exit j) v
    Live (frame y (duration as)) (j-↑(span (a::as))) (output v as) (load us blank) := by
  rw [exit_at]
  have e : Running (alter (frame x (a.time+1)) (a.exit j) v) (a.exit j) v as us :=
    Entry.replace (h.next g) v
  exact e.after r

end Rule30.HeadFork
