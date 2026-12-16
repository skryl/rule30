import Rule30.DoubleRelayReelMerge

/-!
Retiming the sensitive pair of scans. Five extra western pins move
the next high slot to site −2 or −1 and make it available before
the failed second read at tick 30, site −12. The ordinary and edited trajectories are certified
for every eastern continuation.
-/
namespace Rule30.DoubleRelay.Reel.Catch
open Packet Routing Routing.Op
open Plan.Packed (join)
set_option Elab.async false

def code (s : Bool) := if s then 231515166 else 231515177
def extra (s : Bool) := if s then 10 else 11
def ticks (s : Bool) := 11+extra s
def site (s : Bool) : Int := -29+ticks s
def data (a g : Bool) := 9+64*a.toNat+128*g.toNat
def next (s v : Bool) := if s then !v else v
def out (s v : Bool) := data (next s v) (s || v)
def clip (s : Bool) (x : Row) := Has x (-29) 29 (code s)
def lane (a g : Bool) (x : Row) := Has x 0 8 (data a g)
def switch (f : Bool) (x : Row) := if f then Recurrent.toggle x (-1) else x
def split (f : Bool) (x : Row) := switch f (run x 11)
def endRow (s f : Bool) (x : Row) := run (split f x) (extra s)
def turn (s f : Bool) (x : Row) : Row := fun i => endRow s f x (i+site s)
def branch (a f : Bool) := (!a) ^^ f

variable {x y : Row} {a g s f : Bool}

theorem clip.scan (h : clip s x) : (Reel.scan s).Present x := by
  have t (s : Bool) : code s=join 1 5 (if s then 30 else 9) (Reel.scan s).bits :=
    by decide +revert +kernel
  rw [clip,t] at h
  exact (Has.split (n:=5) (m:=24) h).2

theorem lane.cell (h : lane a g x) : Reel.cell x a true true := by
  have t (a g : Bool) : agree 7 (data a g) (field a true true)=true :=
    by decide +revert +kernel
  exact Has.replace h (by decide : 7≤8) (t _ _)

theorem lane.guard (h : lane a g x) : x 7=g := by
  have t (a g : Bool) : (data a g).testBit 7=g := by decide +revert +kernel
  exact (h 7 (by decide)).symm.trans (t _ _)

theorem lane.high (h : lane a g x) : x 6=a := by
  have t (a g : Bool) : (data a g).testBit 6=a := by decide +revert +kernel
  exact (h 6 (by decide)).symm.trans (t _ _)

theorem normal (s : Bool) (x : Row) : endRow s false x=run x (ticks s) := by
  rw [ticks,run_add]
  rfl

theorem seen (h : clip s x) (q : lane a g x) : run x 11 (-1)=(!a) := by
  rw [emitted h.scan q.cell]
  cases a <;> rfl

theorem touched (h : clip s x) (q : lane a g x) (f : Bool) :
    split f x (-1)=branch a f := by
  cases f <;> simp [split,switch,Recurrent.toggle,seen h q,branch]

theorem only (x : Row) (i : Int) : split true x i≠run x 11 i ↔ i= -1 :=
  Recurrent.toggle_one _ _ _

private def width (g : Bool) := 21+2*g.toNat
private def input (s a g : Bool) (r : Fin 4) := join 1 37 (join 1 29 (code s) (data a g)) r.val
private def mid (s a g : Bool) (r : Fin 4) := evolve (input s a g r) 11
private def edit (f : Bool) (v : Nat) := if f then v ^^^ (1 <<< 17) else v
private def first (s v : Bool) := (if s then 2366 else 2316)+8192*v.toNat
private def wall (s : Bool) := if s then 408 else 442

private theorem pre (s a g : Bool) (r : Fin 4) : (a || g)=true →
    cert 39 (input s a g r) 11 (width g) (mid s a g r) "13133"=true :=
  by decide +revert +kernel

private theorem post (s a g f : Bool) (r : Fin 4) : (a || g)=true →
    let u := edit f (mid s a g r)
    let v := branch a f
    cert (width g) u 4 14 (first s v) "31"=true ∧
    cert (width g) u 8 10 (wall s) "3311"=true ∧
    (cert (width g) u (extra s) 8 (out s v) "3331"=true ∨
     cert (width g) u (extra s) 8 (out s v) "33113"=true ∨
     cert (width g) u (extra s) 8 (out s v) "31331"=true ∨
     cert (width g) u (extra s) 8 (out s v) "33131"=true) := by
  decide +revert +kernel

private theorem trace (h : clip s x) (q : lane a g x) (u : (a || g)=true) (f : Bool) :
    Has (run (split f x) 4) (-14) 14 (first s (branch a f)) ∧
    Has (run (split f x) 8) (-10) 10 (wall s) ∧
    Has (endRow s f x) (site s) 8 (out s (branch a f)) := by
  obtain ⟨r,e⟩ := more (Has.append h q) 2
  have m : Has (run x 11) (-18) (width g) (mid s a g r) := certified e (pre _ _ _ r u)
  have d : Has (split f x) (-18) (width g) (edit f (mid s a g r)) := by
    cases f
    · exact m
    · exact Recurrent.changed m 17
  obtain ⟨c,b,w⟩ := post s a g f r u
  refine ⟨certified d c,certified d b,?_⟩
  rw [site,ticks,Int.natCast_add,← Int.add_assoc]
  rcases w with w|w|w|w <;> exact certified d w

theorem exposed (h : clip s x) (q : lane a g x) (u : (a || g)=true) (f : Bool) :
    run (split f x) 4 (-1)=split f x (-1) := by
  have e (s v : Bool) : (first s v).testBit 13=v := by decide +revert +kernel
  rw [touched h q]
  exact ((trace h q u f).1 13 (by decide)).symm.trans (e _ _)

theorem caught (h : clip s x) (q : lane a g x) (u : (a || g)=true) (f : Bool) :
    lane (next s (split f x (-1))) (s || split f x (-1)) (turn s f x) := by
  rw [touched h q]
  intro j hj
  rw [show data _ _=out s (branch a f) from rfl,(trace h q u f).2.2 j hj,turn]
  congr 1
  omega

/-- The control half-line is identical after the intervention. -/
theorem protectedSide (h : clip s x) (q : lane a g x) (u : (a || g)=true) (f : Bool) :
    LeftEq (turn s f x) (turn s false x) := by
  have e : LeftEq (run (split f x) 8) (run (split false x) 8) := by
    intro j hj
    by_cases l : -10≤j
    · exact common (trace h q u f).2.1 (trace h q u false).2.1 j l (by omega)
    · refine light_cone (fun i _ hi => ?_)
      cases f
      · rfl
      · exact Classical.byContradiction (fun p => by
          have := (only x i).mp p
          omega)
  intro j hj
  unfold turn endRow
  have l : 8≤extra s ∧ extra s≤11 := by cases s <;> decide
  have z : site s≤ -7 := by cases s <;> decide
  rw [show extra s=8+(extra s-8) by omega,run_add,run_add]
  exact light_cone (fun i _ hi => e i (by omega))

end Rule30.DoubleRelay.Reel.Catch
