import Rule30.PacketSpatial
import Rule30.LampStopCarrier29RimQuarterDuetBridgeAddress

/-! A fixed-time blank left exterior has only finitely many possible
periodic prehistories up to a finite patch. The actual phases at
absolute sites can therefore be fixed on an unbounded address family. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Palette
open Diagonal.Packets
open Plan.Packed (pack pack_lt pack_bit)

def Often (P : Nat → Prop) := ∀m,∃i,m≤i ∧ P i

theorem color (f : Nat → Nat) {P : Nat → Prop} (p : Often P) {B : Nat}
    (h : ∀i,P i → f i<B) : ∃k,Often fun i => P i ∧ f i=k := by
  induction B generalizing P with
  | zero =>
    obtain ⟨i,_,g⟩ := p 0
    exact False.elim (Nat.not_lt_zero _ (h i g))
  | succ B ih =>
    by_cases g : Often (fun i => P i ∧ f i=B)
    · exact ⟨B,g⟩
    have e : ∃m,∀i,m≤i → P i → f i≠B := by
      apply Classical.byContradiction
      intro no
      apply g
      intro m
      apply Classical.byContradiction
      intro a
      exact no ⟨m,fun i l b t => a ⟨i,l,b,t⟩⟩
    obtain ⟨m,v⟩ := e
    have t : Often (fun i => m≤i ∧ P i) := by
      intro n
      obtain ⟨i,l,a⟩ := p (max n m)
      exact ⟨i,by omega,by omega,a⟩
    obtain ⟨k,w⟩ := ih t (fun i a => by have := h i a.2;have := v i a.1 a.2;omega)
    refine ⟨k,fun n => ?_⟩
    obtain ⟨i,l,⟨_,a⟩,r⟩ := w n
    exact ⟨i,l,a,r⟩

def Pattern (x : Row) (p w : Nat) := ∃m : Nat,∀k≥m,x (-↑k)=w.testBit (k%p)

theorem encode {x : Row} {d p : Nat} (h : 0<p)
    (e : ∀k≥d,x (-↑(k+p:Nat))=x (-↑k)) :
    ∃w<2^p,Pattern x p w := by
  let f (j : Nat) := x (-↑(d*p+j:Nat))
  refine ⟨pack f p,pack_lt _ _,d*p,?_⟩
  have a : d≤d*p := by simpa using Nat.mul_le_mul_left d h
  intro k l
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases g : d*p+p≤k
    · have y := ih (k-p) (by omega) (by omega)
      rw [←e (k-p) (by omega),Nat.sub_add_cancel (by omega)] at y
      rw [show (k-p)%p=k%p by
        have u := Nat.add_mod_right (k-p) p
        symm
        rwa [Nat.sub_add_cancel (by omega)] at u] at y
      exact y
    have u : k%p=k-d*p := by
      have z := Nat.add_mul_mod_self_right (k-d*p) d p
      rw [Nat.sub_add_cancel l,Nat.mod_eq_of_lt (show k-d*p<p by omega)] at z
      exact z
    rw [pack_bit,decide_eq_true (Nat.mod_lt _ h),Bool.true_and,u]
    unfold f
    rw [Nat.add_sub_of_le l]

theorem options {x : Row} {n t : Nat} (h : ∀i< -↑n,frame x t i=false) :
    ∃p,0<p ∧ p≤2^(2*t) ∧ ∃w<2^p,Pattern x p w := by
  have q : Spatial.Determined x (-↑n-1) (2*t) := by
    intro i hi j hj e
    exact Spatial.cancel e ((h i (by omega)).trans (h j (by omega)).symm)
  obtain ⟨d,p,m,l,u⟩ := q.repeats
  refine ⟨p,m,by omega,encode (d:=n+1+d) m ?_⟩
  intro k v
  rw [show (-↑(k+p:Nat):Int)= -↑k-↑p by omega]
  exact u _ (by omega)

theorem uniform {x : Nat → Row} {t : Nat}
    (h : ∀i,∃n : Nat,∀j< -↑n,frame (x i) t j=false) :
    ∃p w,0<p ∧ p≤2^(2*t) ∧ w<2^p ∧ Often (fun i => Pattern (x i) p w) := by
  have v (i : Nat) : ∃p,0<p ∧ p≤2^(2*t) ∧ ∃w<2^p,Pattern (x i) p w := by
    obtain ⟨_,g⟩ := h i
    exact options g
  let f (i : Nat) := Classical.choose (v i)
  have z (i : Nat) : 0<f i ∧ f i≤2^(2*t) ∧ ∃w<2^(f i),Pattern (x i) (f i) w :=
    Classical.choose_spec (v i)
  obtain ⟨p,u⟩ := color f (P:=fun _ => True) (fun n => ⟨n,Nat.le_refl _,trivial⟩)
    (B:=2^(2*t)+1) (fun i _ => Nat.lt_succ_of_le (z i).2.1)
  let g (i : Nat) := Classical.choose (z i).2.2
  have a (i : Nat) : g i<2^(f i) ∧ Pattern (x i) (f i) (g i) :=
    Classical.choose_spec (z i).2.2
  obtain ⟨w,k⟩ := color g u (B:=2^p) (fun i e => by rw [←e.2];exact (a i).1)
  obtain ⟨i,_,⟨_,b⟩,c⟩ := k 0
  refine ⟨p,w,by rw [←b];exact (z i).1,by rw [←b];exact (z i).2.1,
    by rw [←b,←c];exact (a i).1,fun n => ?_⟩
  obtain ⟨j,l,⟨_,r⟩,s⟩ := k n
  exact ⟨j,l,by rw [←r,←s];exact (a j).2⟩

end Adjust.Quarter.Duet.Bridge.Palette
end Rule30.LampStop.Carrier29.Rim
