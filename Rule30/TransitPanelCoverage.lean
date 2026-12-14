import Rule30.TransitPanelTrace

/-!
A bounded search computes the dates of any pair of requested codes
and of the subsequent physical response. All three searches succeed
for each alignment. The dates are independent of the four data sites.
-/
namespace Rule30.Transit.Panel
open Packed

namespace Packed
variable {w n r m : Nat}

private theorem fold_hit (h : (fold w n).testBit r=true) :
    ∃ z, bit w r z=true := by
  induction n generalizing w with
  | zero =>
    rw [fold,Nat.testBit_and,Bool.and_eq_true] at h
    exact ⟨0,by simpa [bit] using h.1⟩
  | succ n ih =>
    rw [fold] at h
    obtain ⟨z,q⟩ := ih h
    rw [bit,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at q
    rcases q with u|v
    · exact ⟨z,u⟩
    exact ⟨2^n+z,by rwa [bit,show 32*(2^n+z)+r=32*2^n+(32*z+r) by omega]⟩

def find (w r m : Nat) : Nat → Nat
  | 0 => m
  | n+1 => if bit w r (m+n) then m+n else find w r m n

def Hit (w r m n t : Nat) := m≤t ∧ t<m+n ∧ bit w r t=true

private theorem found (h : ∃ z, Hit w r m n z) : Hit w r m n (find w r m n) := by
  induction n with
  | zero => obtain ⟨z,l,u,_⟩ := h;omega
  | succ n ih =>
    rw [find]
    split
    · exact ⟨by omega,by omega,by assumption⟩
    next miss =>
      obtain ⟨z,l,u,v⟩ := h
      have neq : z≠m+n := fun eq => miss (eq ▸ v)
      obtain ⟨a,b,c⟩ := ih ⟨z,l,by omega,v⟩
      exact ⟨a,by omega,c⟩

theorem seek (k : Nat) (hr : r<32)
    (cover : fold ((w >>> (32*m)) &&& Plan.Packed.ones (32*n)) k=Plan.Packed.ones 32) :
    Hit w r m n (find w r m n) := by
  have h := congrArg (fun a : Nat => a.testBit r) cover
  simp only [Plan.Packed.ones_bit,decide_eq_true hr] at h
  obtain ⟨z,v⟩ := fold_hit h
  rw [bit,Nat.testBit_and,Nat.testBit_shiftRight,Plan.Packed.ones_bit,Bool.and_eq_true,
    decide_eq_true_eq] at v
  exact found ⟨m+z,by omega,by omega,
    by rw [bit,show 32*(m+z)+r=32*m+(32*z+r) by omega,v.1]⟩

end Packed

def Code.wave (q : Code) := select q.a (q.b false) (q.b true)
  (q.d false false) (q.d true false) (q.d false true) (q.d true true)
  (q.h false) (q.h true) q.i

def Code.early (q : Code) (r : Nat) := find q.wave r 0 cut
def Code.late (q : Code) (r : Nat) := find q.wave r cut (finish-cut)

variable {x : Row} {j : Int} {r t : Nat}

theorem Code.first (q : Code) (hr : r<32) :
    Hit q.wave r 0 cut (q.early r) := by
  apply seek 14 hr
  simpa only [Nat.mul_zero,Nat.shiftRight_zero] using
    (Packed.checked q.a (q.b false) (q.b true) (q.d false false) (q.d true false)
      (q.d false true) (q.d true true) (q.h false) (q.h true) q.i).1

theorem Code.last (q : Code) (hr : r<32) :
    Hit q.wave r cut (finish-cut) (q.late r) :=
  seek 14 hr (Packed.checked _ _ _ _ _ _ _ _ _ _).2

private theorem accept_data (q : Code) (s : Cells) (hr : r<32) (ht : t<ticks)
    (h : bit q.wave r t=true) : (trace s r t).read=q.act s := by
  simp only [Code.wave,select,bit,Nat.testBit_and,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,u⟩,v⟩,y⟩,z⟩ := h
  have ha : bit (A s.a) r t=(s.a ^^ q.a) := by
    have eq := accept_bit hr ht a
    rw [A,invert_bit _ _ hr ht,Bool.false_xor] at eq
    rw [A,invert_bit _ _ hr ht,eq]
  have hb : bit (B s.a s.b) r t=(s.b ^^ q.b s.a) := by
    have eq : bit (B s.a false) r t=q.b s.a := by
      cases s.a
      · exact accept_bit hr ht b
      · exact accept_bit hr ht c
    rw [B,invert_bit _ _ hr ht,Bool.false_xor] at eq
    rw [B,invert_bit _ _ hr ht,eq]
  have hd : bit (D s.a s.b s.c) r t=(q.d s.a s.b ^^ (s.c && (q.h s.a ^^ (s.b && q.i)))) := by
    cases s.c <;> cases s.b <;> cases s.a <;>
      simp only [Bool.false_and,Bool.true_and,Bool.xor_false] <;>
      first | exact accept_bit hr ht d | exact accept_bit hr ht e |
        exact accept_bit hr ht f | exact accept_bit hr ht g |
        exact accept_bit hr ht u | exact accept_bit hr ht v |
        exact accept_bit hr ht y | exact accept_bit hr ht z
  rw [trace,Cells.read,Code.act]
  simp only [ha,hb,hd]

theorem Driven.perform (h : Driven x j r) (q : Code) (ht : t<ticks)
    (hit : bit q.wave r t=true) : read (Ruler.frame x t) j=q.act (cells x j) := by
  rw [read,h.trace ht]
  exact accept_data q _ h.1 ht hit

theorem Driven.early (h : Driven x j r) (q : Code) :
    read (Ruler.frame x (q.early r)) j=q.act (cells x j) :=
  h.perform q (Nat.lt_trans (q.first h.1).2.1 (by decide)) (q.first h.1).2.2

theorem Driven.late (h : Driven x j r) (q : Code) :
    read (Ruler.frame x (q.late r)) j=q.act (cells x j) :=
  h.perform q (Nat.lt_trans (q.last h.1).2.1 (by decide)) (q.last h.1).2.2

end Rule30.Transit.Panel
