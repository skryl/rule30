import Rule30.DoubleRelayBobbinTrackRetryColumnTrial

/-! A three-outcome detector with no expected clock bits. After
arming, a single station recognizes 0*10, 0*110 or 0*111. These
outcomes depend on just two extra cells beyond the dark interval. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
open Rotor.Front.Pair.Compass
open Queue (Panel)
open HeadContact (Clear)
set_option Elab.async false

inductive Badge where
  | short
  | pass
  | long
  deriving DecidableEq, Repr

def check (a b : Bool) := if a then if b then Badge.long else Badge.pass else Badge.short
def Signal (x : Row) (c : Int) (b : Badge) :=
  ∃u,First x c u ∧ check (run x (u+1) c) (run x (u+2) c)=b

theorem Signal.unique {x : Row} {c : Int} {u v : Badge} (a : Signal x c u) (b : Signal x c v) :
    u=v := by
  obtain ⟨i,h,rfl⟩ := a
  obtain ⟨p,g,rfl⟩ := b
  rw [h.unique g]

theorem signal_pass {x : Row} {c : Int} : Signal x c .pass ↔ Mark x c := by
  have h (a b : Bool) : check a b=.pass ↔ a=true ∧ b=false := by
    cases a <;> cases b <;> decide
  simp only [Signal,Mark,h]

theorem signal_view (x : Row) (T a : Nat) (c : Int) (b : Badge) :
    Signal (run (view x T) a) c b ↔ Signal (run x a) (c+↑T) b := by
  simp only [Signal,First,←run_add,view_run]

theorem signal_of {x : Row} {s : Int} {d a : Nat} (p : x s=true) (g : Clear x s (2*d+1))
    (l : a≤d) :
    Signal (run x a) (s-↑d) (check (!x (s-↑(2*d:Nat)-1)) (x (s-↑(2*d:Nat)-2))) := by
  have f := initial p g
  refine ⟨d-a,⟨?_,?_⟩,?_⟩
  · rw [←run_add,Nat.add_sub_of_le l];exact f.1
  · intro t z
    rw [←run_add];exact f.2 _ (by omega)
  rw [←run_add,←run_add,show a+(d-a+1)=d+1 by omega,
    show a+(d-a+2)=d+2 by omega,second_bit p g]
  cases y : x (s-↑(2*d:Nat)-1)
  · rw [third_bit p g y]
  rfl

variable (q : Panel)
theorem passing {x : Row} {d i a : Nat} (h : q.clear i x=true)
    (l : a≤d) (m : 2*d+2<q.distance i) :
    Signal (run x a) (q.source-↑d) .pass := by
  obtain ⟨p,g⟩ := Copper.corridor q _ _ h
  exact signal_pass.mpr ((precise p (g.short (by omega : 2*d+1≤q.distance i)) l).mpr
    ⟨g _ (by omega) (by omega),g _ (by omega) (by omega)⟩)

def block (i : Nat) := if 2*reach q i+1=q.distance i then Badge.short else Badge.long

theorem blocking {x : Row} {a i : Nat} (h : q.touch x i)
    (l : a≤reach q i) :
    Signal (run x a) (q.source-↑(reach q i)) (block q i) := by
  obtain ⟨p,g⟩ := Copper.corridor q _ _ h.1
  have v := q.geometry i
  have m : 2*reach q i+1≤q.distance i := by unfold reach;omega
  have c := signal_of p (g.short m) l
  unfold block
  split
  next e =>
    rw [show q.source-↑(2*reach q i:Nat)-1=q.tap i by omega,h.2] at c
    exact c
  next e =>
    have b : q.distance i=2*reach q i+2 := by unfold reach at *;omega
    rw [g _ (by omega : q.source-↑(q.distance i:Nat)<q.source-↑(2*reach q i:Nat)-1) (by omega),
      show q.source-↑(2*reach q i:Nat)-2=q.tap i by omega,h.2] at c
    exact c

end Rule30.DoubleRelay.Bobbin.Track.Retry.West.Column
