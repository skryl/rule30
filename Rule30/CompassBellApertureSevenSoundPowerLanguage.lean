import Rule30.CompassBellApertureSevenSoundPowerNeighbor

/-! Every finite automaton confuses positive and negative
inputs of the same length and in the same arbitrarily high
bracket. It may read the data or the literal eight-cell slots. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Rotor.Front.Pair.Compass.Ring.Peak.Color (Count regular)
open SparseTag (Bits)

namespace Language
variable {S : Type} (s : Count S) (op : S → Bool → S)

def march (x : S) (b : Bool) (n : Nat) := (List.replicate n b).foldl op x

theorem further (x : S) (b : Bool) (n m : Nat) :
    march op x b (n+m)=march op (march op x b n) b m := by
  rw [march,←show List.replicate n b++List.replicate m b=List.replicate (n+m) b by simp,
    List.foldl_append];rfl

include s in
theorem loop (x : S) (b : Bool) :
    ∃i p : Nat,0<p ∧ i+p≤s.size ∧ march op x b i=march op x b (i+p) := by
  apply Classical.byContradiction
  intro e
  suffices s.size+1≤s.size by omega
  apply Rotor.Front.Pair.Compass.Triad.numbers (fun i => s.index (march op x b i))
    _ _ (fun i _ => s.below _)
  intro i j l u r
  have a := s.distinct _ _ r
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim (e ⟨i,j-i,by omega,by omega,by rw [Nat.add_sub_of_le (by omega)];exact a⟩)
  · exact h
  exact False.elim (e ⟨j,i-j,by omega,by omega,by rw [Nat.add_sub_of_le (by omega)];exact a.symm⟩)

include s in
theorem periodAt (x : S) (b : Bool) :
    ∃p,0<p ∧ p≤s.size ∧ ∀m≥s.size,∀k,march op x b (m+p*k)=march op x b m := by
  obtain ⟨i,p,h,l,r⟩ := loop s op x b
  have a (v : Nat) (u : i≤v) : march op x b (v+p)=march op x b v := by
    rw [show v+p=i+p+(v-i) by omega,further,←r,←further,Nat.add_sub_of_le u]
  refine ⟨p,h,by omega,?_⟩
  intro m g k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,a _ (by omega),ih]

def line (m n : Nat) := List.replicate m true++List.replicate n false

theorem measure (m n : Nat) : number (line m n)=m+2 := by
  simp [line,number,Transfer.sum,Transfer.copies]

theorem atLevel {w : Bits} {d : Nat} (h : Bound (number w) d) : bracket w=d := by
  have l := (range w).1
  have a : d≤(number w-1).log2 := (Nat.le_log2 (by omega)).mpr (by have := h.1;omega)
  have b : (number w-1).log2<d+1 := (Nat.log2_lt (by omega)).mpr (by
    have r : number w≤2^(d+1) := h.2;omega)
  unfold bracket;omega

include s in
theorem collision (x : S) (d : Nat) (h : s.size*s.size+s.size+2<2^d) :
    ∃u v : Bits,u.length=v.length ∧ bracket u=d ∧ bracket v=d ∧
      Power (number u) ∧ ¬Power (number v) ∧ u.foldl op x=v.foldl op x := by
  let m := top d-2
  obtain ⟨p,a,b,g⟩ := periodAt s op x true
  obtain ⟨q,l,r,f⟩ := periodAt s op (march op x true m) false
  have small := Nat.mul_le_mul b r
  have big := Nat.mul_pos a l
  have z : top d=2^d*2 := Nat.pow_succ ..
  have i : s.size≤m-p*q := by unfold m;omega
  refine ⟨line m s.size,line (m-p*q) (s.size+p*q),?_,?_,?_,?_,?_,?_⟩
  · simp [line];omega
  · apply atLevel
    rw [measure];unfold Bound m;omega
  · apply atLevel
    rw [measure];unfold Bound m;omega
  · exact ⟨d+1,by rw [measure];unfold m top;rw [Nat.pow_succ];omega⟩
  · rw [measure,exactBracket (d:=d) (by unfold Bound m;omega)]
    unfold m;omega
  rw [line,line,List.foldl_append,List.foldl_append]
  have u := g _ i q
  rw [Nat.sub_add_cancel (by omega)] at u
  change march op (march op x true m) false s.size=
    march op (march op x true (m-p*q)) false (s.size+p*q)
  rw [←u,Nat.mul_comm p q,f _ (Nat.le_refl _)]

theorem sufficesLarge (w : Bits) (d : Nat) (a : bracket w=d) :
    Two.alarm.eventually (code.row w) ↔ number w=top d := by
  rw [(verdict w).1,choose w,a]

private theorem pull (w : Bits) (x : S) :
    (raw w).foldl op x=
      D.foldl op (w.foldl (fun y b => (slot b).foldl op y)
        ((slot true++slot true).foldl op x)) := by
  have z (u : Bits) (y : S) :
      (u.flatMap slot).foldl op y=u.foldl (fun t b => (slot b).foldl op t) y := by
    induction u generalizing y with
    | nil => rfl
    | cons b u ih => rw [List.flatMap_cons,List.foldl_append,ih,List.foldl_cons]
  simp only [raw,slots,List.flatMap_cons,List.foldl_append,z]

theorem hard {L : Bits → Prop} (d : Nat)
    (h : ∀w : Bits,d≤bracket w → (L w ↔ Two.alarm.eventually (code.row w))) : ¬regular L := by
  rintro ⟨T,⟨c⟩,x,f,b,g⟩
  let j := d+c.size*c.size+c.size+2
  have l : c.size*c.size+c.size+2<2^j :=
    Nat.lt_of_le_of_lt (by unfold j;omega) Nat.lt_two_pow_self
  obtain ⟨u,v,_,a,r,p,q,t⟩ := collision c f x j l
  have k := (g u).mpr ((h _ (by rw [a];unfold j;omega)).mpr ((verdict u).1.mpr p))
  rw [t] at k
  exact q ((verdict v).1.mp ((h _ (by rw [r];unfold j;omega)).mp ((g v).mp k)))

theorem rawHard {L : Bits → Prop} (d : Nat)
    (h : ∀w : Bits,d≤bracket w → (L (raw w) ↔ Two.alarm.eventually (code.row w))) : ¬regular L := by
  rintro ⟨T,⟨c⟩,x,f,b,g⟩
  apply hard (L:=fun w => L (raw w)) d h
  refine ⟨T,⟨c⟩,(slot true++slot true).foldl f x,fun y b => (slot b).foldl f y,
    fun y => b (D.foldl f y),?_⟩
  intro w
  have e := g (raw w)
  rw [pull] at e
  exact e

end Language
end Rule30.Watched.Control.Seven.Edge.Sound.Population
