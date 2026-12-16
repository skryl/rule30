import Rule30.CompassBellApertureSevenSoundPortRivetOctaveDrain

/-! A fixed number of possible zero positions per generated
block. Occupied positions remove one zero each. A vacant
position repeats the same source state. Every command appears. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Octave
open Compass.Pulse (Word)

def flags (w : Word) := w.flatMap (List.replicate 4)
def used (w : Word) (j : Nat) := ((flags w).take j).count true
def stop (m : Nat) := batch m+4*m
def endSlot (m : Nat) := stop m+2
def index (w : Word) (k : Nat) :=
  min k (batch w.length)+used w (k-batch w.length)+(k-stop w.length)
def active (w : Word) (k : Nat) :=
  if batch w.length≤k ∧ k<stop w.length then (flags w)[k-batch w.length]?.getD false
  else true
def pending (s : Ink) (w : Word) (j : Nat) :=
  ((flags w).drop j).flatMap (fun d=>if d then [s.1] else []) ++ [s.2]

variable {w : Word} {k j : Nat}

theorem size (w : Word) : (flags w).length=4*w.length ∧ (flags w).count true=count w := by
  induction w with
  | nil => exact ⟨rfl,rfl⟩
  | cons d w ih =>
    obtain ⟨a,b⟩ := ih
    rw [flags] at a b
    unfold count at b
    cases d <;> simp [flags,count,a,b,List.count_cons,List.count_append] <;> omega

theorem before (h : k≤batch w.length) : index w k=k := by
  simp [index,Nat.min_eq_left h,used,Nat.sub_eq_zero_of_le h,
    show k-stop w.length=0 by unfold stop;omega]

theorem during (h : j≤4*w.length) : index w (batch w.length+j)=batch w.length+used w j := by
  simp [index,Nat.add_sub_cancel_left,show batch w.length+j-stop w.length=0 by unfold stop;omega]

theorem later (w : Word) (j : Nat) : index w (stop w.length+j)=signal w+j := by
  have h : batch w.length≤stop w.length+j := by unfold stop;omega
  rw [index,Nat.min_eq_right h,used,List.take_of_length_le (by rw [(size w).1];unfold stop;omega),
    (size w).2,Nat.add_sub_cancel_left]
  rfl

theorem endIndex (w : Word) (j : Nat) : index w (endSlot w.length+j)=finish w+j := by
  rw [endSlot,Nat.add_assoc,later,finish,Nat.add_assoc]

theorem advance (w : Word) (k : Nat) :
    index w (k+1)=index w k+(active w k).toNat := by
  by_cases h : k<batch w.length
  · rw [before (by omega),before (by omega),active,if_neg (by omega)]
    rfl
  by_cases a : k<stop w.length
  · obtain ⟨i,rfl⟩ : ∃i : Nat,k=batch w.length+i := ⟨k-batch w.length,by omega⟩
    have l : i<4*w.length := by unfold stop at a;omega
    have u : i<(flags w).length := by rw [(size w).1];omega
    rw [Nat.add_assoc,during (by omega),during (by omega),active,if_pos (by omega),
      Nat.add_sub_cancel_left,List.getElem?_eq_getElem u,used,used,
      List.take_succ_eq_append_getElem u,List.count_append,←Nat.add_assoc]
    simp [List.count_cons];cases (flags w)[i] <;> rfl
  obtain ⟨i,rfl⟩ : ∃i : Nat,k=stop w.length+i := ⟨k-stop w.length,by omega⟩
  rw [Nat.add_assoc,later,later,active,if_neg (by omega)]
  exact (Nat.add_assoc _ _ _).symm

theorem covers (w : Word) (i : Nat) : ∃k,index w k=i := by
  have existsAt (k : Nat) (h : i≤index w k) : ∃u,index w u=i := by
    induction k with
    | zero => exact ⟨0,by rw [before (by omega)] at h ⊢;omega⟩
    | succ k ih =>
      by_cases e : i≤index w k
      · exact ih e
      refine ⟨k+1,?_⟩
      rw [advance] at h ⊢
      cases a : active w k <;> rw [a] at h <;> simp at h ⊢ <;> omega
  exact existsAt (stop w.length+i) (by rw [later];omega)

theorem earlyIndex (h : k<endSlot w.length) : index w k<finish w := by
  by_cases a : k<batch w.length
  · rw [before (by omega)];unfold finish signal;omega
  by_cases v : k<stop w.length
  · obtain ⟨i,rfl⟩ : ∃i : Nat,k=batch w.length+i := ⟨k-batch w.length,by omega⟩
    rw [during (by unfold stop at v;omega)]
    have z := congrArg (List.count true) (List.take_append_drop i (flags w))
    rw [List.count_append,(size w).2] at z
    unfold finish signal used;omega
  obtain ⟨j,rfl⟩ : ∃j : Nat,k=stop w.length+j := ⟨k-stop w.length,by omega⟩
  rw [later];unfold finish;unfold endSlot at h;omega

theorem pend (w : Word) (j : Nat) :
    (current w (batch w.length+used w j)).tape=pending bits w j := by
  have z := congrArg (List.count true) (List.take_append_drop j (flags w))
  rw [List.count_append,(size w).2] at z
  rw [drain _ (by unfold used;omega),cfg,pending,show count w-used w j=
    ((flags w).drop j).count true by unfold used;omega]
  have a (l : Word) : List.replicate (l.count true) false=
      l.flatMap (fun d=>if d then [bits.1] else []) := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      cases d <;> simp [List.count_cons,List.replicate_succ,ih,bits]
  rw [a];rfl

end Octave

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
