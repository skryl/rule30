import Rule30.TwoReachEastResident
import Rule30.TwoColumnHeightFour

/-!
One independent source of physical gates. An event occurs exactly
at the first time a two-counter table halts. All scheduling uses
only the number of labels, entry label and operand range. The table
and the two actual operands enter through separate literal tests.
-/
namespace Rule30.Two.Reach.Race
open Feedback.Five (State eval)
open Barrington (Script Cycle)
open Rule30.Two.Column.Path (covers)

structure Shape where
  m : Nat
  q : Ray.Label m
  b : Nat

structure Job (d : Shape) where
  table : Ray.Table d.m
  x : Nat
  y : Nat
  hx : x<d.b
  hy : y<d.b

namespace Shape
def candidates (d : Shape) (h : Nat) := Rule30.Two.Column.Path.batch d.q d.b h
def Total (d : Shape) (k : Nat) := Rule30.Two.Column.Path.complete d.q d.b k

def script (d : Shape) (h : Nat) (rot : Cycle) : Script (Paths.Atom d.m) :=
  First.script d.q (d.candidates h) rot

def seen (d : Shape) (h : Nat) :=
  ((First.through d.q h).filter (Rule30.Two.Column.Path.allowed d.q d.b)).length

def cap (d : Shape) := d.b*(d.b*Pool.choices d.m^(d.m+1))

theorem size (d : Shape) (h : Nat) (rot : Cycle) :
    (d.script h rot).length≤(d.candidates h).length*First.unit d.m := by
  apply First.script_size
  intro w l
  exact ⟨h,(First.member (List.mem_filter.mp l).1).2.1⟩

theorem step_seen (d : Shape) (h : Nat) :
    d.seen (h+1)=d.seen h+(d.candidates (h+1)).length := by
  rw [seen,First.through,List.filter_append,List.length_append]
  rfl

theorem bounded (d : Shape) (h : Nat) : d.seen h≤d.cap :=
  Rule30.Two.Column.Path.total _ _ _

theorem empty {d : Shape} {k : Nat} (a : d.Total k) {h : Nat} (l : k≤h) :
    d.candidates h=[] := (Rule30.Two.Column.Path.last _ _ _).mp a h l

theorem exhausted (d : Shape) : ∃ k, d.Total k := by
  obtain ⟨k,g⟩ := Rule30.Two.Column.Path.exhausted d.q d.b
  exact ⟨k,(Rule30.Two.Column.Path.last _ _ _).mpr g⟩

def stop (d : Shape) := Rule30.Two.Column.Path.Height.stages d.m d.b

theorem small {d : Shape} (h : d.m+1≤4) : d.Total d.stop :=
  Rule30.Two.Column.Path.Height.cutoff _ _ h

end Shape

variable {d : Shape}

namespace Job

def initial (x : Job d) : Ray.State d.m := ⟨d.q,x.x,x.y⟩

def read (x : Job d) := Paths.read x.table x.x x.y
def hit (x : Job d) (h : Nat) := (d.candidates h).any (First.verdict x.table x.initial)
def done (x : Job d) (h : Nat) := (List.range (h+1)).any x.hit
def FirstAt (x : Job d) := First.atStep x.table x.initial
def Halts (x : Job d) := Rule30.Halts (step x.table) (stopped x.table) x.initial

theorem fire (x : Job d) (h : Nat) : x.hit h=true ↔ x.FirstAt h := by
  have b : covers x.initial d.b := ⟨x.hx,x.hy⟩
  rw [hit,List.any_eq_true,FirstAt,← Rule30.Two.Column.Path.exists_iff x.table b]
  exact exists_congr fun _ => and_congr_right fun v =>
    (Rule30.Two.Column.Path.accepted x.table v).symm

theorem act (x : Job d) (h : Nat) (rot : Cycle) (s : State) :
    eval ((d.script h rot).map (Barrington.read x.read)) s=rot.effect (x.hit h) s :=
  First.script_ok x.table x.initial (Rule30.Two.Column.Path.distinct d.q d.b h) rot s

theorem once (x : Job d) {i j : Nat} (u : x.hit i=true) (v : x.hit j=true) : i=j := by
  have a := (x.fire _).mp u
  have b := (x.fire _).mp v
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (b.2 _ l a.1)
  · exact l
  exact False.elim (a.2 _ l b.1)

theorem observed (x : Job d) (h : Nat) :
    x.done h=true ↔ ∃ i, i≤h ∧ x.FirstAt i := by
  simp only [done,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,fire]

theorem bounded (x : Job d) (h : Nat) :
    x.done h=true ↔ ∃ i, i≤h ∧ stopped x.table (iterateSource (step x.table) x.initial i) :=
  (x.observed h).trans (First.early _ _ _)

theorem terminal (x : Job d) : x.Halts ↔ ∃ h, x.done h=true := by
  constructor
  · rintro ⟨h,v⟩
    exact ⟨h,(x.bounded _).mpr ⟨_,Nat.le_refl _,v⟩⟩
  rintro ⟨h,v⟩
  obtain ⟨i,_,a⟩ := (x.bounded _).mp v
  exact ⟨i,a⟩

theorem earlier (x : Job d) (h : Nat) : x.done (h+1)=(x.done h || x.hit (h+1)) := by
  rw [done,List.range_succ,List.any_append,done]
  simp

theorem fresh (x : Job d) {h : Nat} (g : x.hit (h+1)=true) : x.done h=false := by
  apply Bool.eq_false_iff.mpr
  intro z
  obtain ⟨i,l,v⟩ := (x.observed _).mp z
  have := x.once g ((x.fire i).mpr v)
  omega

theorem cutoff (x : Job d) {k h : Nat} (a : d.Total k) (l : k≤h) : x.hit h=false := by
  rw [hit,Shape.empty a l]
  rfl

end Job
end Rule30.Two.Reach.Race
