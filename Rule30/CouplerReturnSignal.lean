import Rule30.CouplerReturnBoard

/-! A generated Track decision is delivered on the first eligible
fully clear sample after the common threshold. The width arithmetic
may vary with the original Queue age. -/
namespace Rule30.Coupler.Return
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxHeartbeats 470000
set_option exponentiation.threshold 640
set_option maxRecDepth 10000
set_option Elab.async false

variable {P w : Word} {q h : Nat} {b : Bool}
open Rotor.Front.Pair.Compass
open Queue.Flare.Focus.Path (state live)
open Weave (clock)
open Queue (Panel panel launch body install)
open Queue.Flare
open Corridor (Clear)
open Corridor.Terminal (socket pin)

open Corridor.Terminal (Landing echoAt)

def Aligned (P : Word) (q h : Nat) (w : Word) (b : Bool) :=
  Reads w q h b ∧ multiple P q h w%2=b.toNat

theorem aligned (P : Word) (q h : Nat) (b : Bool) : Aligned P q h (seed q h b) b :=
  ⟨choice ..,chosen ..⟩

private theorem broad (q k m : Nat) (b : Bool) (y : k%2=b.toNat)
    (l : bound q<k) (v : 4+2*b.toNat+8*m<2^(96*q+141)) :
    ∃ n,0<n ∧ 2*k=4+2*b.toNat+8*m+4+4*n := by
  rw [bound,show 96*q+160=96*q+141+19 by omega,Nat.pow_add,
    show 2^19=524288 by decide] at l
  exact ⟨(2*k-(4+2*b.toNat+8*m+4))/4,by omega,by omega⟩

theorem later (g : Shape P q) (x : Aligned P q h w b) :
    ∃ n,0<n ∧ age w+duration P q h w=
      echoAt (3*index q h) (atStep P w (index q h)) n := by
  obtain ⟨_,u,v,l,_⟩ := selected g x.1
  have t := Nat.lt_of_lt_of_le (Queue.bounded (b::u)) (Nat.pow_le_pow_right (by decide)
    (by omega : 3*(b::u).length≤96*q+141))
  rw [Queue.body] at t
  obtain ⟨n,p,z⟩ := broad q _ _ b x.2
    (Nat.lt_of_lt_of_le (prepared P q h).1 (range P q h w).1) t
  refine ⟨n,p,?_⟩
  rw [(timing P x.1.1).2,rank,Nat.pow_succ,Nat.mul_assoc,z,echoAt,v,Queue.formula,Queue.body,
    Queue.skip,if_neg (by decide),Nat.pow_succ,Nat.pow_add _ _ 2,show 2^2=4 by decide]
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc]
  omega

theorem landing (g : Shape P q) (x : Aligned P q h w b) :
    ∃ n,0<n ∧ Landing (upper P q h w) (depth P q h w) (plateAt P)
      (3*index q h) (atStep P w (index q h)) n := by
  obtain ⟨n,p,z⟩ := later g x
  have v : Corridor.length (depth P q h w)=(plateAt P).P*duration P q h w :=
    (fits P x.1.1).2
  refine ⟨n,p,?_⟩
  intro i _
  rw [←Corridor.Terminal.retained _ (depth P q h w) _ _ (by unfold Corridor.Terminal.ray;omega),v,
    show pin (depth P q h w)+↑i=center P q h w+((plateAt P).tap (rank q h)+↑i)+
      ↑((plateAt P).P*duration P q h w:Nat) by
        unfold center Corridor.Terminal.ray;rw [v];omega]
  change run (row P q h w) _ _=_
  rw [retained P x.1.1 _ _ (by omega),z];rfl

theorem detected (g : Shape P q) (x : Aligned P q h w b) :
    Column.detects ((code P q h).row w) ↔ Stops (machine P).compile (false,w) := by
  obtain ⟨_,_,e⟩ := landing g x
  obtain ⟨_,u,t,_,_⟩ := selected g x.1
  rw [encoded P x.1.1,row,e.alarm (by unfold index;omega) (fits P x.1.1).1,
    result g x.1,t]
  cases b <;> simp

theorem fixedSite (g : Shape P q) (h : Nat) (b : Bool) :
    Column.detects ((code P q h).row (seed q h b)) ↔
      Stops (machine P).compile (false,seed q h b) :=
  detected g (aligned ..)

end Rule30.Coupler.Return
