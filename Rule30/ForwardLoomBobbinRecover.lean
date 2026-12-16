import Rule30.ForwardLoomBobbinRecoverTimer
import Rule30.ForwardLoomBobbinSuffixErase

/-! A suffix of polynomial size can reset any specified FIFO prefix.
All sufficiently late sweep numbers are available. The same schedule
works for every requested target. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Recover
open Action (act below)
open Suffix (offsets walk)
set_option Elab.async false

def time (w : Tape) := Suffix.budget (4*w.length)+2

theorem time_exact (w : Tape) : time w = 24*w.length^2+10*w.length+2 := by
  have a := Suffix.exactBudget (4*w.length)
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at a
  rw [time,Nat.pow_two]
  omega

theorem swept (w s : Tape) : below w (s++[0])=walk (offsets w) s.reverse := by
  induction s generalizing w with
  | nil => rfl
  | cons p s ih =>
    rw [List.cons_append,below,ih,List.reverse_cons,Suffix.walk.append,
      Suffix.walk,Suffix.walk,Suffix.step,Suffix.shifted]

theorem erase (p : Digit) (w : Tape) : ∃s : Tape,
    s.length+1≤time w ∧ below w (p::s)=[] := by
  let a := (send p w).ones
  have b := Suffix.bound a
  have c : a.length≤2*w.length := by
    unfold a
    rw [Suffix.extent]
    exact Suffix.bound _
  obtain ⟨s,l,h⟩ := Suffix.vanish (4*w.length) (offsets a) (by omega)
  refine ⟨s.reverse++[0],?_,?_⟩
  · rw [List.length_append,List.length_reverse,time]
    change s.length+1+1≤_
    omega
  rw [below,swept,List.reverse_reverse]
  exact h

def Ready (p : Digit) (w s : Tape) := below w (p::s)=[]

theorem schedule (p : Digit) (w : Tape) (n : Nat) (h : time w≤n) :
    ∃s : Tape, s.length+1=n ∧ Ready p w s := by
  obtain ⟨s,l,e⟩ := erase p w
  let t := Drift.flat (n-(s.length+1))
  refine ⟨s++t,?_,?_⟩
  · rw [List.length_append,show t.length=n-(s.length+1) from List.length_replicate]
    omega
  rw [Ready,←List.cons_append,below.append,e]
  exact (Drift.Sends.empty t).2

def suffix (p : Digit) (w s : Tape) (d : State) :=
  code (act w (p::s)) (s++[d.write]) d.ones

theorem reset {p : Digit} {w s : Tape} (a : Ready p w s) (d : State) :
    turns ⟨p,w++suffix p w s d⟩ (s.length+1)=d := by
  have h := realizes (act w (p::s)) (s++[d.write]) d.ones (by rw [Action.length];simp)
  have e := Scale.joined (a:=w) (i:=p::s) rfl
    (show p::act (suffix p w s d) (act w (p::s))=(p::s)++[d.write] by rw [suffix,h.1];rfl)
  rw [List.length_cons,suffix,h.2,show below w (p::s)=[] from a,List.nil_append] at e
  exact e

theorem size (p : Digit) (w s : Tape) (d : State) :
    (suffix p w s d).length≤60*((s.length+1+1)/2)^3+5*d.ones.length := by
  have e := cost (act w (p::s)) (s++[d.write]) d.ones (by rw [Action.length];simp)
  rw [Action.length,List.length_cons] at e
  exact e

theorem arbitrary (p : Digit) (w : Tape) (n : Nat) (h : time w≤n) :
    ∃s : Tape, ∀d : State,
      turns ⟨p,w++suffix p w s d⟩ n=d ∧
      (suffix p w s d).length≤60*((n+1)/2)^3+5*d.ones.length := by
  obtain ⟨s,e,a⟩ := schedule p w n h
  refine ⟨s,?_⟩
  intro d
  rw [←e]
  exact ⟨reset a d,size ..⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Recover
