import Rule30.HiddenTileCedarReplay

/-! A literal choice of the next raw Queue singleton. Every occupied
generated head and every miss selects a branch of the following
card. The cell used as a selector is an ordinary Rule 30 output. -/
namespace Rule30.HiddenTile.Maple
open Fir (view)
open Pine (Below)
open Difference.Pivot.Port (Card applyAll paint Prepared edit)

def elapsed (k : Nat) := 12965*k
def atSite (j : Int) (k : Nat) := j-8695*↑k
def prepare (j : Int) (c : Card) (y : Row) :=
  paint j c (Cedar.prepare (j-7) false y)
def line (j : Int) : List Card → Row → Row
  | [], y => y
  | c::cs, y => prepare j c (line (j-8695) cs y)
def State (x : Row) (j : Int) (s : Bool) (cs : List Card) (y : Row) :=
  x j=s ∧ Below x j (line j cs y)

variable {x y : Row} {s b : Bool} {j : Int} {as cs : List Card} {c : Card}

theorem State.menu (g : State x j s (c::cs) y) :
    Prepared x j s c (Cedar.prepare (j-7) false (line (j-8695) cs y)) := g

theorem State.change (g : State x j s (c::cs) y) (l r f : Bool) :
    State (edit x j l r f) j (s ^^ f) (c.flip l r::cs) y :=
  g.menu.variants l r f

theorem State.entry (g : State x j s (c::cs) y) :
    Cedar.Entry (run x 7) (j-7) (c.use s) false (line (j-8695) cs y) := g.menu.next

theorem State.next (g : State x j s (c::cs) y) :
    State (run x 12965) (j-8695) (c.use s) cs y := by
  have z := g.entry.output
  rw [←run_add,show j-7-8688=j-8695 by omega,Bool.xor_false] at z
  exact z

theorem elapsed_succ (k : Nat) : elapsed (k+1)=12965+elapsed k := by unfold elapsed;omega

theorem atSite_succ (j : Int) (k : Nat) : atSite j (k+1)=atSite (j-8695) k := by
  unfold atSite;omega

theorem State.after (g : State x j s (as++cs) y) :
    State (run x (elapsed as.length)) (atSite j as.length) (applyAll s as) cs y := by
  induction as generalizing x s j with
  | nil =>
    rw [List.length_nil,atSite,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact g
  | cons c as ih =>
    rw [List.cons_append] at g
    rw [List.length_cons,elapsed_succ,atSite_succ,applyAll,run_add]
    exact ih g.next

theorem State.finish (g : State x j s cs y) :
    let z := run x (elapsed cs.length)
    let i := atSite j cs.length
    z i=applyAll s cs ∧ Below z i y := by
  have h : State x j s (cs++[]) y := by rwa [List.append_nil]
  exact h.after

theorem State.handoff (g : State x j s (as++cs) y) :
    run x (elapsed as.length) (atSite j as.length)=applyAll s as := g.after.1

def stage (x : Row) (j : Int) (n : Nat) :=
  view (run x (elapsed n+8642)) (atSite j n-8696)
def tape (x : Row) (j : Int) (n : Nat) := view (stage x j n) 709

theorem State.ready (g : State x j s (as++c::cs) y) :
    Cedar.Ready (stage x j as.length) (c.use (applyAll s as))
      (view (line (atSite j as.length-8695) cs y) (atSite j as.length-8696)) := by
  have h := g.after.entry.ready
  rw [Bool.xor_false,show atSite j as.length-7-8689=atSite j as.length-8696 by omega,
    ←run_add,←run_add] at h
  exact h

theorem State.window (g : State x j s (as++c::cs) y) :
    Spruce.Window (tape x j as.length) (c.use (applyAll s as)) := g.ready.window

def select (x : Row) (j : Int) (s : Bool) := if s then !x (j-7) else x (j-4)

theorem State.selection (g : State x j s (as++c::cs) y) (b : Bool) :
    select (run x (elapsed as.length)) (atSite j as.length) b=c.use b := by
  obtain ⟨l,r,_⟩ := g.after.menu.cells
  rw [select,l,r]
  cases b <;> simp [Card.use,Difference.Pivot.answer]

theorem State.transfer (g : State x j s (as++c::cs) y) :
    let t := elapsed as.length
    let i := atSite j as.length
    let z := run x t
    let u := tape x j as.length
    z (i-4)=c.first ∧ z (i-7)=(!c.second) ∧
    u 29=select z i (z i) ∧
    (Cedar.occupied u ↔ Cedar.result u=true) ∧
    Cedar.result u=run x (t+12965) (i-8695) := by
  obtain ⟨l,r,e⟩ := g.after.menu.cells
  dsimp only
  rw [g.selection,e,Cedar.result,g.window.lastBit,run_add,g.after.next.1]
  exact ⟨l,r,g.window.firstBit,(Cedar.transcript g.window 0).2.2.2.2.2,rfl⟩

theorem positions (x : Row) (j : Int) (k : Nat) :
    tape x j k 29=run x (elapsed k+8642) (atSite j k-7958) ∧
    Cedar.result (tape x j k)=run x (elapsed k+8740) (atSite j k-7865) := by
  constructor
  · rw [tape,stage,view,view]
    congr 1;omega
  rw [Cedar.result,tape,stage,Fir.view_run,Fir.view_run,←run_add,view,view,
    show elapsed k+8642+98=elapsed k+8740 by omega]
  congr 1;omega

theorem State.branch {d : Card} (g : State x j s (as++c::d::cs) y) :
    let k := as.length
    let z := run x (elapsed (k+1))
    let i := atSite j (k+1)
    let v := select z i (Cedar.result (tape x j k))
    (∀b,Spruce.reader.parse (tape x j (k+1)) 0 [b]=true ↔ b=v) ∧
    tape x j (k+1) 29=v ∧
    (Cedar.occupied (tape x j (k+1)) ↔ v=true) := by
  have q : State x j s ((as++[c])++d::cs) y := by
    rwa [List.append_assoc,List.singleton_append]
  have w := q.window
  have u := q.selection
  simp only [List.length_append,List.length_cons,List.length_nil,Difference.Pivot.Port.extend,
    applyAll] at w u
  dsimp only
  rw [u,Cedar.result,g.window.lastBit]
  exact ⟨Cedar.parsed w,w.firstBit,(Cedar.transcript w 0).2.2.2.2.2⟩

end Rule30.HiddenTile.Maple
