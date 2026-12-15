import Rule30.DoubleTapeDispatchAttach

/-! Absolute sites for the circulating carry. At the chosen tick,
one change to one cell reverses every subsequent incoming command,
written digit bit and outgoing copy, with no change of script. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
open Ruler
open Two.Feedback.Five
set_option Elab.async false

def Started (s : Script) (x : Row) (t : Nat) := Active s 0 (focus x t)
def instant (s : Script) (t i : Nat) := t+time s i+5411
def site (s : Script) (i : Nat) := 1+position s i-5341+address 0 (s i).1
def changed (s : Script) (x : Row) (t i : Nat) := flip (run x (instant s t i)) (site s i)
def other (s : Script) (x : Row) (t i n : Nat) :=
  let k := i+1+n
  shift (run (changed s x t i) (t+time s k-instant s t i)) (1+position s k)

variable {s : Script} {x : Row} {t : Nat}

theorem moved (x : Row) (a : Int) (t w : Nat) :
    Guarded.after (shift x a) t w=shift (run x t) (a+t-w) := by
  funext i
  rw [Guarded.after,move,shift,shift,frame,shift]
  congr 1
  omega

theorem Started.atVisit (h : Started s x t) (i : Nat) : Active s i (visit s x t i) := by
  have a := Guarded.living h.1 h.2 i
  rw [visit.stage]
  exact ⟨a.1,a.2.2.1⟩

theorem visit.next (s : Script) (x : Row) (t i : Nat) :
    visit s x t (i+1)=destination (visit s x t i) (s i).1 := by
  rw [visit.stage,visit.stage,Guarded.next]
  rfl

theorem Started.forever (h : Started s x t) (i : Nat) :
    let z := visit s x t i
    let y := visit s x t (i+1)
    let c := (s i).1
    let b := (s i).2
    Round z c ∧ y 1=true ∧ y 0=(z 0 ^^ b) ∧ y 0=(copied z c ^^ (c ^^ b)) := by
  have a := h.atVisit i
  dsimp only
  rw [visit.next]
  exact ⟨a.next.1,a.next.2.1.2,a.next.2.2.1,(emit a.input a.2).1⟩

theorem physical (s : Script) (x : Row) (t i : Nat) :
    frame (issue (visit s x t i)) 35=
      shift (run x (instant s t i)) (1+position s i-5341) := by
  funext j
  rw [visit,issue.time,moved,move,shift,frame]
  simp only [shift,←run_add,instant]
  rw [show t+time s i+5376+35=t+time s i+5411 by omega]
  exact congrArg (run x (t+time s i+5411)) (by omega)

theorem copied.site (s : Script) (x : Row) (t i : Nat) :
    copied (visit s x t i) (s i).1=(!run x (instant s t i) (Loop.site s i)) := by
  rw [copied,wire,raw,←Ruler.add,show 7+28=35 by decide,physical,shift,Loop.site,Int.add_comm]

theorem swapped.site (s : Script) (x : Row) (t i : Nat) :
    swapped (issue (visit s x t i)) (s i).1=
      shift (changed s x t i) (1+position s i-5341) := by
  funext j
  rw [swapped,toggle,wire,raw,←Ruler.add,show 7+28=35 by decide,physical]
  simp only [shift,changed,flip,Direction.Cascade.force,Loop.site]
  split <;> split
  · congr 2
    omega
  · omega
  · omega
  rfl

theorem other.first (s : Script) (x : Row) (t i : Nat) :
    other s x t i 0=altered (visit s x t i) (s i).1 := by
  rw [other,Nat.add_zero,altered,swapped.site,moved]
  have l := lengths (s i).1
  have e : t+time s (i+1)-instant s t i=ticks (s i).1-35 := by
    rw [time.step,instant,period];omega
  rw [e]
  apply congrArg
  unfold position
  rw [time.step,size.step,period,span]
  omega

theorem other.next (s : Script) (x : Row) (t i n : Nat) :
    other s x t i (n+1)=destination (other s x t i n) (s (i+1+n)).1 := by
  have later : instant s t i≤t+time s (i+1+n) := by
    induction n with
    | zero =>
      have := lengths (s i).1
      rw [Nat.add_zero,time.step]
      unfold instant period
      omega
    | succ n ih => rw [←Nat.add_assoc,time.step];omega
  rw [other,other,destination,moved,←run_add,←Nat.add_assoc (i+1)]
  have e : t+time s (i+1+n+1)-instant s t i=
      t+time s (i+1+n)-instant s t i+period (s (i+1+n)).1 := by
    rw [time.step];omega
  rw [e]
  apply congrArg
  unfold position
  rw [time.step,size.step]
  omega

theorem Started.opposite (h : Started s x t) (i n : Nat) :
    Active s (i+1+n) (other s x t i n) ∧ other s x t i n 0=(!visit s x t (i+1+n) 0) := by
  induction n with
  | zero =>
    rw [Nat.add_zero,other.first,visit.next]
    exact (h.atVisit i).next.2.2.2
  | succ n ih =>
    rw [←Nat.add_assoc,visit.next,other.next,ih.1.next.2.2.1,(h.atVisit _).next.2.2.1,ih.2]
    refine ⟨ih.1.next.2.1,?_⟩
    cases visit s x t (i+1+n) 0 <;> cases (s (i+1+n)).2 <;> decide

theorem Started.persistent (h : Started s x t) (i n : Nat) :
    let m := i+1+n
    let a := visit s x t m
    let b := other s x t i n
    let c := (s m).1
    Round a c ∧ Round b c ∧ b 0=(!a 0) ∧ b 1=true ∧
    due (later b 608) 6=(!due (later a 608) 6) ∧ copied b c=(!copied a c) := by
  obtain ⟨a,r⟩ := h.opposite i n
  have u := (h.atVisit (i+1+n)).next.1
  have v := a.next.1
  dsimp only
  refine ⟨u,v,r,a.2,?_,?_⟩
  · rw [v.1.2.2.2.1,u.1.2.2.2.1,r]
  rw [v.2.2,u.2.2,v.1.2.2.2.1,u.1.2.2.2.1,r]
  cases visit s x t (i+1+n) 0 <;> cases (s (i+1+n)).1 <;> decide

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Loop
