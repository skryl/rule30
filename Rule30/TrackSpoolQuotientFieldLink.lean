import Rule30.TrackSpoolQuotientFieldEdit
import Rule30.TrackSpoolQuotientLinkMachine

/-!
A two-Link.division controller driving the infinite field. This board
replaces the stationary detector with a train. Both raw arrays
remain present on the same orbit as every subsequent XOR.
-/
namespace Rule30.TrackSpool.Quotient.Field
open LampStop.Octave (Op Edge execute tape tape_append starts flow)

theorem through (q : Fin 8) (u v : List Op) :
    let j : Int := -(1224*↑u.length)
    let z := run (board q (u++v)) (3552*u.length)
    Edge z j .a (execute u q) ∧
    ∀r,r<j → z r=tape j v (feed (u++v).length) r := by
  obtain ⟨a,b⟩ := starts (tape 0 (u++v) (feed (u++v).length)) 0 q
  conv at b => intro r l;rhs;rw [tape_append]
  have e := flow a b
  rw [Int.zero_sub] at e
  exact e

namespace Divide
open LampStop.Octave (execute_append)

def program (w : Tape) := board 0 (Link.script w)
def head (n : Nat) : Int := -(1224*↑(8*n+120:Nat))
def mask (f : Bool) (x : Row) (n : Nat) :=
  Link.read f (run x (3552*(8*n+120))) (head n) (4*n)
def flag (w : Tape) := decide (w.count true%4≠0)
def place (w : Tape) (i : Nat) := port (program w) (Link.slots w.length) i

theorem display (w : Tape) (f : Bool) :
    mask f (program w) w.length=Link.axis f (Link.enter w) (Link.strip w) := by
  obtain ⟨a,b⟩ := through 0 (Link.header w) (Link.body (Link.strip w) ++ Link.tail)
  have e : Link.header w ++ (Link.body (Link.strip w) ++ Link.tail)=Link.script w := (List.append_assoc ..).symm
  rw [e,Link.header_size,Link.header_read] at a
  rw [e,Link.header_size] at b
  simp only [tape_append] at b
  have h := Link.all f a (v:=Link.strip w) b
  rw [Link.strip_size] at h
  exact h

theorem computed (w : Tape) : bit 0 (Link.script w)=flag w := by
  unfold bit flag
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq,Link.script,execute_append,execute_append,
    Link.header_read,Link.body_step,Link.closed,Link.tail_ok]
  have p : ∀q,Link.pack q≠0 ↔ q≠0 := by decide +kernel
  rw [p,Ne,Link.normal]
  rfl

theorem all (w : Tape) (i : Nat) : Stream (program w) (place w i) (flag w) := by
  have a := stream 0 (Link.script w) i
  dsimp only at a
  rw [Link.size,computed] at a
  exact a

theorem physical (w : Tape) :
    let x := program w
    let n := w.length
    let u := mask false x n
    let v := mask true x n
    u.count true=Link.division (w.count true) ∧ v=Link.thin u ∧
    v.count true=Link.division (Link.division (w.count true)) ∧
    ∀i,Stream x (place w i) (decide (u.count true%2≠0)) := by
  dsimp only
  rw [display,display]
  obtain ⟨m,k,l⟩ := Link.pair w
  refine ⟨m,k,l,?_⟩
  unfold Link.a at m
  rw [m,show decide (Link.division (w.count true)%2≠0)=flag w by
    apply Bool.eq_iff_iff.mpr
    rw [flag,decide_eq_true_eq,decide_eq_true_eq,Link.division]
    split <;> omega]
  exact all w

open Link.Machine (represents state after)

theorem machine (x y : Nat) (w : Tape) (e : represents w (state x y)) :
    let z := program w
    let n := w.length
    let u := mask false z n
    let v := mask true z n
    represents u (after x y 1) ∧ represents v (after x y 2) ∧ v=Link.thin u ∧
    ∀i,Stream z (place w i) (decide (x≤1)) := by
  obtain ⟨m,k,l,g⟩ := physical w
  change w.count true=Two.Prime.pack x y at e
  rw [e,Link.Machine.delta] at m
  rw [e,Link.Machine.delta,Link.Machine.delta] at l
  dsimp only
  refine ⟨?_,?_,k,?_⟩
  · rw [represents,Link.Machine.one];exact m
  · rw [represents,Link.Machine.second];exact l
  rw [m] at g
  have t := Two.Prime.testX (x-1) y
  rw [show decide (x≤1)=decide (Two.Prime.pack (x-1) y%2≠0) by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,decide_eq_true_eq]
    omega]
  exact g

end Divide
end Rule30.TrackSpool.Quotient.Field
