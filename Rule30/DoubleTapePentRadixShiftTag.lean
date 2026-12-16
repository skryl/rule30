import Rule30.DoubleTapePentRadixShiftCarry

/-! Ordinary cyclic tags. Every other appendant is empty.
The other appendants independently range over ε, 1, 01, 11.
The start ranges over the same four words. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
open Ivy.Fifo (takeOne line)
open Queue (tape)
open Pair (bits)

namespace Schedule

def letter (p : Schedule) (m : Nat) := start (p.data m)
def rules (p : Schedule) (n : Nat) := if n%2=0 then p.letter (n/2) else []
def source (p : Schedule) (d : Nat) (l : 0<d) : CTS.Program :=
  ⟨2*d,Nat.mul_pos (by decide) l,fun i => p.rules i.val⟩

variable (p : Schedule) {d : Nat}

theorem rule0 (m : Nat) : p.rules (2*m)=p.letter m := by
  rw [rules,if_pos (by omega),Nat.mul_div_cancel_left _ (by decide)]
theorem rule1 (m : Nat) : p.rules (2*m+1)=[] := if_neg (by omega)

theorem Repeats.mod {p : Schedule} (h : p.Repeats d) (m : Nat) :
    p.data (m%d)=p.data m := by
  have a : 0<d := h.1
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases e : m<d
    · rw [Nat.mod_eq_of_lt e]
    have b : m-d+d=m := by omega
    have u := ih (m-d) (by omega)
    have z := h.2 (m-d)
    rw [b] at z
    conv => lhs;rw [←b,Nat.add_mod_right]
    exact u.trans z.symm

theorem Repeats.rule {p : Schedule} (h : p.Repeats d) (k : Nat) :
    Ivy.Fifo.table (p.source d h.1) k=p.rules k := by
  change p.rules (k%(2*d))=_
  unfold rules
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self]
  simp only [letter,h.mod]

theorem issueWord (a d : Data) :
    takeOne (start d) (start a)=tape (out a d) := by
  rcases a with ⟨h,j⟩
  rcases d with ⟨u,v⟩
  cases h <;> cases j <;> cases u <;> cases v <;> rfl

theorem remove (a d : Data) :
    takeOne [] (tape (out a d))=start (roll a d) := by
  rcases a with ⟨h,j⟩
  rcases d with ⟨u,v⟩
  cases h <;> cases j <;> cases u <;> cases v <;> rfl

theorem move (a : Data) (k : Nat) :
    takeOne (p.rules k) (tape (p.packet a k))=tape (p.packet a (k+1)) := by
  obtain ⟨m,h|h⟩ : ∃m,k=2*m ∨ k=2*m+1 := ⟨k/2,by omega⟩
  · rw [h,p.rule0,p.begin,p.written,letter]
    exact issueWord _ _
  rw [h,p.rule1,p.written,show 2*m+1+1=2*(m+1) by omega,p.begin,current]
  exact remove _ _

theorem Repeats.line {p : Schedule} (h : p.Repeats d) (a : Data) (k : Nat) :
    Ivy.Fifo.line (p.source d h.1) (start a) k=tape (p.packet a k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Ivy.Fifo.tick,h.rule,ih,p.move]

theorem Repeats.fits {p : Schedule} (h : p.Repeats d) (a : Data) :
    Queue.Fits (p.source d h.1) (start a) := by
  intro k
  rw [Queue.fits,h.line,tape.round]

end Schedule

variable {x : Row} {p : Schedule} {d : Nat} {a : Data}

theorem Installed.word (s : Installed x p a) (l : p.Repeats d) (k : Nat) :
    Station.Ready (orbit x k) p.operations k
      (Queue.input (line (p.source d l.1) (start a) k)) := by
  rw [l.line,tape.round]
  exact s.after k

theorem Installed.alarm (s : Installed x p a) (l : p.Repeats d) (t : Nat) :
    (found x t ↔ ∃k,t=anchor k ∧ line (p.source d l.1) (start a) k=[]) ∧
    (detector.fires (run x t) ↔ ∃k,t=anchor k ∧ line (p.source d l.1) (start a) k=[]) := by
  have e : ∀k,p.packet a k=4 ↔ line (p.source d l.1) (start a) k=[] := by
    intro k
    rw [←(l.fits a k).empty,l.line,tape.round]
  simp only [←e]
  exact ⟨Station.Ready.vertical s t,Station.Ready.spatial s t⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
