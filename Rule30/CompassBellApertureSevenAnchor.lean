import Rule30.CompassBellApertureSevenClose
import Rule30.CompassBellApertureSevenStripeSource

/-!
One fixed scanner for a finite patch with an alternating left
exterior and a period-15 right exterior. An isolated tag marks the
left boundary. A pair of adjacent tags follows the physical alarm.
-/
namespace Rule30.Watched.Control.Seven.Edge.Anchor
open FeedRail Scan

structure Support (s : Row) (L R : Nat) : Prop where
  apart : 2≤L
  left : Closed (shift L s)
  right : ∀ i : Int,15*R<i → s i=wall 0 i

variable {s : Row} {L R d : Nat}

theorem Support.stable (h : Support s L R) (d : Nat) :
    Closed (shift L (run s d)) := by
  rw [←moved]
  induction d with
  | zero => exact h.left
  | succ d ih => exact ih.next

theorem Support.previous (h : Support s L R) (d : Nat) :
    run s d (0-↑L-1)=false := by
  have z := h.stable d 1
  rw [shift,show -↑(1:Nat)-(L:Int)=0-↑L-1 by omega] at z
  exact z

theorem Support.far (h : Support s L R) (d : Nat) (i : Int) (l : 15*R+d<i) :
    run s d i=wall d i := by
  induction d generalizing i with
  | zero => exact h.right _ (by omega)
  | succ d ih =>
    rw [run,step,ih _ (by omega),ih _ (by omega),ih _ (by omega),behind]

def detect (_ : Time) (_ b c : Digit) := tag b && tag c && !bit b && bit c
def scheme : Scheme := ⟨detect,16,fill,fun _ => false⟩
abbrev table := scanner scheme

def label (L d i : Nat) := decide (i=d ∨ i=d+L ∨ i=d+L+1)

structure Link (s : Row) (L d : Nat) (x : Line) : Prop where
  data : ∀ i : Nat,bit (x (d+i))=run s d (↑i-↑L)
  marks : ∀ i : Nat,tag (x i)=label L d i

variable {x : Line}

theorem Link.selected (g : Link s L d x) (l : 2≤L) (i : Nat) :
    (tag (lag x 1 i) && tag (x i))=true ↔ i=d+L+1 := by
  rw [Bool.and_eq_true,g.marks,lag]
  split
  · rw [g.marks,label,label,decide_eq_true_eq,decide_eq_true_eq]
    omega
  simp [show tag 0=false by rfl,show i≠d+L+1 by omega]

theorem Link.isolated (g : Link s L d x) (l : 2≤L) (i : Nat) :
    (tag (lag x 1 (d+1+i)) &&
      !(tag (lag x 2 (d+1+i)) || tag (x (d+1+i))))=true ↔ i=0 := by
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,g.marks,lag,
    if_pos (show 1≤d+1+i by omega)]
  split
  · simp only [g.marks,label,decide_eq_true_eq,decide_eq_false_iff_not]
    omega
  simp [g.marks,label,show tag 0=false by rfl]
  omega

theorem Link.advance (g : Link s L d x) (h : Support s L R) :
    Link s L (d+1) (produceBy scheme (Edge.phase d) x) := by
  constructor
  · intro i
    have a : bit (lag x 1 (d+1+i))=run s d (↑i-↑L) := by
      rw [lag,if_pos (by omega),show d+1+i-1=d+i by omega,g.data]
    have b : bit (x (d+1+i))=run s d (↑i-↑L+1) := by
      rw [show d+1+i=d+(i+1) by omega,g.data,show (↑(i+1:Nat)-↑L:Int)=↑i-↑L+1 by omega]
    rw [produceBy,cell,(Scan.read _ _).1,a,b,run,step]
    congr 1
    cases i with
    | zero => rw [if_pos ((g.isolated h.apart _).mpr rfl)];exact (h.previous d).symm
    | succ i =>
      rw [if_neg (mt (g.isolated h.apart _).mp (by omega)),lag,if_pos (by omega),
        show d+1+(i+1)-2=d+i by omega,g.data]
      congr 1;omega
  intro i
  rw [produceBy,cell,(Scan.read _ _).2,lag]
  split
  · rw [g.marks,label,label];congr 1;apply propext;omega
  rw [show tag 0=false by rfl,label,decide_eq_false (by omega)]

theorem Link.test (g : Link s L d x) (l : 2≤L) (i : Nat) :
    Scan.probe scheme (Edge.phase d) x i=true ↔ i=d+L+1 ∧ alarm.fires (run s d) := by
  change detect (Edge.phase d) (lag x 2 i) (lag x 1 i) (x i)=true ↔ _
  rw [detect,Bool.and_eq_true,Bool.and_eq_true,g.selected l i,Bool.not_eq_true',Watched.alarm_iff]
  by_cases e : i=d+L+1
  · subst i
    rw [lag,if_pos (by omega),Nat.add_sub_cancel,g.data,
      show d+L+1=d+(L+1) by omega,g.data,
      show (↑L-↑L:Int)=0 by omega,show (↑(L+1:Nat)-↑L:Int)=1 by omega]
    simp
  simp [e]

end Rule30.Watched.Control.Seven.Edge.Anchor
