import Rule30.DoubleTapePentRadixTripleStreamCarry

/-! A family of ordinary cyclic tag programs. Each pair of literals
specifies one appendant and is followed by two empty appendants.
The third digit is computed by the physical gate. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
open Ivy.Fifo (takeOne line)
open Queue (tape)
open Pair (bits)

namespace Schedule

def letter (p : Schedule) (m : Nat) := tape (bits (p.u m) (p.v m) (p.test m))
def rules (p : Schedule) (n : Nat) := if n%3=0 then p.letter (n/3) else []
def source (p : Schedule) (d : Nat) (l : 0<d) : CTS.Program :=
  ⟨3*d,Nat.mul_pos (by decide) l,fun i => p.rules i.val⟩

variable (p : Schedule) {d : Nat}

theorem rule0 (m : Nat) : p.rules (3*m)=p.letter m := by
  rw [rules,if_pos (by omega),Nat.mul_div_cancel_left _ (by decide)]
theorem rule1 (m : Nat) : p.rules (3*m+1)=[] := if_neg (by omega)
theorem rule2 (m : Nat) : p.rules (3*m+2)=[] := if_neg (by omega)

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
  change p.rules (k%(3*d))=_
  unfold rules
  rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self]
  simp only [letter,test,u,v,h.mod]

theorem issue (t a b c : Bool) :
    takeOne (tape (bits a b c)) (tape (bits t false false))=
      tape (bits (t && a) (t && b) (t && c)) := by decide +revert +kernel

theorem remove (a b c : Bool) :
    takeOne [] (tape (bits a b c))=tape (bits b c false) := by decide +revert +kernel

theorem move (k : Nat) :
    takeOne (p.rules k) (tape (p.packet k))=tape (p.packet (k+1)) := by
  obtain ⟨m,h|h|h⟩ : ∃m,k=3*m ∨ k=3*m+1 ∨ k=3*m+2 := ⟨k/3,by omega⟩
  · rw [h,p.rule0,p.begin,p.written,letter,issue,live]
  · rw [h,p.rule1,p.written,p.moved,remove]
  rw [h,p.rule2,p.moved,remove,show 3*m+2+1=3*(m+1) by omega,p.begin]

theorem Repeats.line {p : Schedule} (h : p.Repeats d) (k : Nat) :
    Ivy.Fifo.line (p.source d h.1) [true] k=tape (p.packet k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Ivy.Fifo.tick,h.rule,ih,p.move]

theorem Repeats.fits {p : Schedule} (h : p.Repeats d) :
    Queue.Fits (p.source d h.1) [true] := by
  intro k
  rw [Queue.fits,h.line,tape.round]

end Schedule

variable {x : Row} {p : Schedule} {d : Nat}

theorem Installed.word (s : Installed x p) (a : p.Repeats d) (k : Nat) :
    Station.Ready (orbit x k) p.operations k
      (Queue.input (line (p.source d a.1) [true] k)) := by
  rw [a.line,tape.round]
  exact s.after k

theorem Installed.alarm (s : Installed x p) (a : p.Repeats d) (t : Nat) :
    (found x t ↔ ∃k,t=anchor k ∧ line (p.source d a.1) [true] k=[]) ∧
    (detector.fires (run x t) ↔ ∃k,t=anchor k ∧ line (p.source d a.1) [true] k=[]) := by
  have e : ∀k,p.packet k=4 ↔ line (p.source d a.1) [true] k=[] := by
    intro k
    rw [←(a.fits k).empty,a.line,tape.round]
  simp only [←e]
  exact ⟨Station.Ready.vertical s t,Station.Ready.spatial s t⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
