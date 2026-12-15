import Rule30.DoubleRelayLoopPath

/-!
An invariant at arbitrary post-comparison launches. It permits any
prior controlled reroutings. Running forward to any lower remaining
height preserves the direction and reads the appropriate stage.
-/
namespace Rule30.Two.Loop
open Recurrent Feedback.Wall
open Choice (board center distance)
open Choice.Index (tag)
open Ferry (Matches Valid)

def Later (a : Stage) := ∀ i j, a≠.pair i j

structure Live (x y : Nat) (g : Bool) (a : Stage) (u : Bool) (z : Row) : Prop where
  later : Later a
  matched : Matches (up x y) (up y x) g (1040*pass x y a) z
  physical : ∃ r, Ready r a.left (gap x y) a u (padding x y) ∧
    z=board r a.left (padding x y)

variable {x y t b : Nat} {a c : Stage} {g u : Bool} {z : Row}

theorem enter (p : Stage.Legal (gap x y) a) (q : Later a) (g : Bool) :
    Live x y g a (decide (y<x)) (run (install x y g) (1040*pass x y a)) := by
  obtain ⟨r,v,_,w⟩ := arrive p q g
  exact ⟨q,fun _ _ => rfl,r,v,w⟩

theorem Later.raw (p : Later a) (d : Nat) :
    a.raw d=Ferry.Job.send a.left (span d-a.left) := by
  cases a <;> first | rfl | exact False.elim (p _ _ rfl)

theorem Live.valid (o : Live x y g a u z) : Stage.Legal (gap x y) a := by
  obtain ⟨_,v,_⟩ := o.physical;exact v.valid

theorem Live.credit (o : Live x y g a u z) :
    Valid (up x y+up y x) (pass x y a) (a.raw (gap x y)) := by
  obtain ⟨_,_,v,_⟩ := arrive o.valid o.later g
  exact v

theorem Live.limit (o : Live x y g a u z) : a.left≤slots x y := by
  have := Stage.short o.valid o.later
  rw [slots,upper];omega

theorem Live.view (o : Live x y g a u z) : View (a.source u) z := by
  obtain ⟨_,v,rfl⟩ := o.physical;exact v.view

theorem Live.alarm (o : Live x y g a u z) (t : Nat) :
    detector.fires (run z t) ↔ t=Choice.time a.left (padding x y) ∧ u=false := by
  obtain ⟨_,v,rfl⟩ := o.physical
  rw [v.tape.alarm,o.later.raw,Ferry.Job.accepts]

theorem Live.read (o : Live x y g a u z) (t : Nat) (p : t<1040) (l : t≤1040*a.left+8)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    current (run z t) b=a.checkpoint u t := by
  have m := o.matched.advance t
  have h := (found o.valid o.later).2.1
  have k : pass x y a≤slots x y := by unfold pass;omega
  rw [observed m p (by omega) (by omega),h]
  obtain ⟨r,v,rfl⟩ := o.physical
  exact v.located o.credit _ l

/-- Move to any later stage, even after earlier controls have been
changed. No retiming or adjustment to any tape cell is required. -/
theorem Live.advance (o : Live x y g a u z) (p : Stage.Legal (gap x y) c) (q : Later c)
    (l : c.left≤a.left) :
    Live x y g c u (run z (1040*(a.left-c.left))) := by
  have k := o.limit
  have m := o.matched.advance (1040*(a.left-c.left))
  rw [show 1040*pass x y a+1040*(a.left-c.left)=1040*pass x y c by unfold pass;omega] at m
  refine ⟨q,m,?_⟩
  obtain ⟨r,v,rfl⟩ := o.physical
  have w := v.tape
  rw [o.later.raw] at w
  obtain ⟨t0,t1⟩ := w.transfer (a.left-c.left) (by omega)
  have := Stage.short o.valid o.later
  rw [show a.left-(a.left-c.left)=c.left by omega] at t0 t1
  rw [show span (gap x y)-a.left+(a.left-c.left)=span (gap x y)-c.left by omega,
    ← q.raw] at t0
  exact ⟨_,⟨p,t0⟩,t1⟩

theorem Live.branch (o : Live x y g a u z) (w : Nat) (h : w<gap x y)
    (l : base (w+1)≤a.left)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let t := 1040*(a.left-base (w+1))+4
    let c := center (base (w+1)) (padding x y)
    current (run z t) b=some (config .branch u (w+1) 0) ∧
    run z t (c+72)=u ∧ run z t (c+74)=u := by
  let j := start (gap x y) w
  have p : Stage.Legal (gap x y) j := by unfold j start;split <;> rw [Stage.Legal] <;> omega
  have q : Later j := by unfold j Later start;split <;> simp
  have e : j.left=base (w+1) := by unfold j start;split <;> simp [Stage.left]
  have r : j.at4 u=some (config .branch u (w+1) 0) := by unfold j start;split <;> rfl
  have a0 := o.advance p q (by omega)
  have look := a0.read 4 (by decide) (by omega) hb
  obtain ⟨r0,v,w0⟩ := a0.physical
  dsimp only
  rw [← e,run_add,look,w0]
  exact ⟨r,v.at4.2,v.at4.1⟩

end Rule30.Two.Loop
