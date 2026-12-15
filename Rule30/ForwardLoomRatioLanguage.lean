import Rule30.ForwardLoomRatio

/-! No regular language separates the two equally long promises.
The proof also applies after restricting the scale to any given
positive multiple. -/
namespace Rule30.SparseTag.Ratio
open Rotor.Front.Pair.Compass.Ring.Peak.Color (Count regular)
open Depth (group)
open Strike (U D)

variable {S : Type} (s : Count S) (step : S → Bool → S)

def flow (x : S) (i : Nat) := (inputs (group i)).foldl step x

theorem advance (x : S) (i j : Nat) :
    flow step x (i+j)=flow step (flow step x i) j := by
  rw [flow,Depth.add,inputs,List.flatMap_append,List.foldl_append]
  rfl

include s in
theorem repeatable (x : S) :
    ∃i p : Nat,0<p ∧ flow step x i=flow step x (i+p) := by
  apply Classical.byContradiction
  intro e
  suffices s.size+1≤s.size by omega
  apply Rotor.Front.Pair.Compass.Triad.numbers (fun i => s.index (flow step x i))
    _ _ (fun i _ => s.below _)
  intro i j _ _ u
  have a := s.distinct _ _ u
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim (e ⟨i,j-i,by omega,by rw [Nat.add_sub_of_le (by omega)];exact a⟩)
  · exact h
  exact False.elim (e ⟨j,i-j,by omega,by rw [Nat.add_sub_of_le (by omega)];exact a.symm⟩)

include s in
theorem multiples (x : S) :
    ∃k : Nat,0<k ∧ ∀r : Nat,0<r → flow step x (k*r)=flow step x k := by
  obtain ⟨i,p,h,e⟩ := repeatable s step x
  have a (v : Nat) (l : i≤v) : flow step x v=flow step x (v+p) := by
    rw [show v+p=i+p+(v-i) by omega,advance,←e,←advance,Nat.add_sub_of_le l]
  let k := p*(i+1)
  have b : i<k := Nat.le_mul_of_pos_left _ h
  have g (r : Nat) : flow step x (k+p*r)=flow step x k := by
    induction r with
    | zero => simp
    | succ r ih => rw [Nat.mul_succ,←Nat.add_assoc,←a _ (by omega),ih]
  refine ⟨k,by omega,?_⟩
  intro r l
  have q : k*r=k+p*((i+1)*(r-1)) := by
    rw [←Nat.mul_assoc]
    change k*r=k+k*(r-1)
    rw [Nat.mul_sub,Nat.mul_one,Nat.add_sub_of_le (Nat.le_mul_of_pos_right k l)]
  rw [q];exact g _

theorem read (x : S) (m n : Nat) :
    (Depth.raw m n false).foldl step x=
      (frame none).foldl step (flow step ((frame D).foldl step (flow step x m)) n) := by
  simp [Depth.raw,Depth.line,Depth.arm,D,Duel.tag,inputs,flow,List.foldl_append]

include s in
theorem collision (x : S) (d : Nat) (hd : 0<d) :
    ∃n : Nat,d∣n+1 ∧ (raw n true).foldl step x=(raw n false).foldl step x := by
  obtain ⟨k,hk,fx⟩ := multiples s step x
  let y := (frame D).foldl step (flow step x k)
  obtain ⟨p,hp,fy⟩ := multiples s step y
  let m := k*p*d
  have hm : 0<m := Nat.mul_pos (Nat.mul_pos hk hp) hd
  have a (z : Nat) (l : 0<z) : flow step x (z*m)=flow step x k := by
    have g := fx (p*d*z) (Nat.mul_pos (Nat.mul_pos hp hd) l)
    rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm _ z] at g
    exact g
  have b (z : Nat) (l : 0<z) : flow step y (z*m)=flow step y p := by
    have g := fy (k*d*z) (Nat.mul_pos (Nat.mul_pos hk hd) l)
    rw [←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm _ z,Nat.mul_comm p k] at g
    exact g
  refine ⟨m-1,by rw [Nat.sub_add_cancel hm];exact Nat.dvd_mul_left _ _,?_⟩
  simp only [raw,if_true,Bool.false_eq_true,if_false,Nat.sub_add_cancel hm,
    read,a 3 (by decide),a 2 (by decide)]
  have q := b 1 (by decide)
  rw [Nat.one_mul] at q
  rw [←show y=(frame D).foldl step (flow step x k) from rfl,q,b 2 (by decide)]

theorem nonregular {L : Bits → Prop} (d : Nat) (hd : 0<d)
    (h : ∀ n,d∣n+1 → ∀b,L (raw n b) ↔ b=true) : ¬regular L := by
  rintro ⟨S,⟨s⟩,x,op,flag,r⟩
  obtain ⟨n,l,u⟩ := collision s op x d hd
  have f := (r _).mpr ((h n l true).mpr rfl)
  rw [u] at f
  exact Bool.false_ne_true ((h n l false).mp ((r _).mp f))

end Rule30.SparseTag.Ratio
