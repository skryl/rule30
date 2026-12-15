import Rule30.CompassBellBatchPass
import Rule30.CompassBellApertureSeparate

/-!
No finite automaton on the literal tag input can predict the
eventual alarm. The argument works with any fixed number of
balanced records before and after a free record.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Batch

open Watched (alarm)
open Ring.Peak

theorem packet_append (xs ys : Inputs) : packet (xs++ys)=packet xs++packet ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨u,v⟩ := x
    simp only [List.cons_append,packet,ih,List.append_assoc]

def ones (m : Nat) := List.replicate m true
def left (xs : Inputs) (m : Nat) := packet xs++(field (ones m)++split)
def right (ys : Inputs) (n : Nat) := (field (ones n)++close)++packet ys

theorem tally (m : Nat) : weight (ones m)=m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show ones (m+1)=true::ones m from rfl,weight,ih]
    simp [Nat.add_comm]

theorem separate (xs ys : Inputs) (a : Equal (counts (xs++ys))) (m n : Nat) :
    alarm.eventually (code.row (left xs m++right ys n)) ↔ m≠n := by
  have g : left xs m++right ys n = packet (xs++(ones m,ones n)::ys) := by
    simp only [left,right,packet_append,packet,List.append_assoc]
  rw [g,show code.row _=board (xs++(ones m,ones n)::ys) from rfl,verdict]
  have e (p : Bits × Bits) (h : p∈xs++ys) : weight p.1=weight p.2 :=
    a _ (List.mem_map.mpr ⟨p,h,rfl⟩)
  constructor
  · rintro ⟨p,r,b⟩
    rcases List.mem_append.mp r with s|s
    · exact (b (e p (List.mem_append.mpr (.inl s)))).elim
    rcases List.mem_cons.mp s with rfl|s
    · simpa only [tally] using b
    exact (b (e p (List.mem_append.mpr (.inr s)))).elim
  intro b
  exact ⟨(ones m,ones n),List.mem_append.mpr (.inr (List.mem_cons_self ..)),
    by simp only [tally];exact b⟩

theorem nonregular (xs ys : Inputs) (a : Equal (counts (xs++ys)))
    {L : Bits → Prop}
    (labels : ∀ m n, L (left xs m++right ys n) ↔
      alarm.eventually (code.row (left xs m++right ys n))) :
    ¬Color.regular L := by
  rintro ⟨S,⟨count⟩,init,step,flag,ok⟩
  let pos (m : Nat) := (left xs m).foldl step init
  have test (m n : Nat) : flag ((right ys n).foldl step (pos m))=true ↔ m≠n := by
    rw [show (right ys n).foldl step (pos m)=(left xs m++right ys n).foldl step init
      by rw [List.foldl_append],ok,labels,separate xs ys a]
  suffices count.size+1≤count.size by omega
  apply Triad.numbers (fun i => count.index (pos i)) _ _ (fun i _ => count.below _)
  intro i j _ _ eq
  have e := count.distinct _ _ eq
  apply Classical.byContradiction
  intro h
  have b := (test i j).mpr h
  rw [e] at b
  exact (test j j).mp b rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Batch
