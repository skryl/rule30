import Rule30.TrackHeartbeatCover

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Only one physical column can have any positive period
outside bounded neighborhoods of a sparse clock.
Both clocks and both periods are allowed to differ. -/

def Carries (x : Row) (a : Int) :=
  ∃(f : Nat → Nat) (p W T : Nat),Ordered f ∧ Sparse f ∧ 0<p ∧
    ∀t,T≤t → run x (t+p) a≠run x t a → Near f t W

variable {x : Row} {a b z : Int}

theorem shortHorizon (a b z : Int) (p q : Nat) :
    ∃C,∀s,horizon a b z p q s≤2*s+C := by
  refine ⟨2*((z-b).toNat+(p*q)*2^width a b)+(b-z).toNat,fun s => ?_⟩
  unfold horizon limit
  omega

theorem twoClocks (d : Center.Edge x z) (l : a<b)
    (u : Carries x a) (v : Carries x b) : False := by
  obtain ⟨f,p,W,T,m,r,hp,c⟩ := u
  obtain ⟨g,q,V,U,n,k,hq,w⟩ := v
  obtain ⟨C,y⟩ := shortHorizon a b z p q
  apply gapPair m n r k C (max W V) (max T U)
  intro s e
  have h := y s
  cases mismatch (T:=s) d l hp hq with
  | inl a =>
    obtain ⟨t,o,i,j⟩ := a
    obtain ⟨l,x₁,x₂⟩ := c t (by omega) j
    exact ⟨t,o,by omega,.inl ⟨l,by omega,by omega⟩⟩
  | inr b =>
    obtain ⟨t,o,i,j⟩ := b
    obtain ⟨l,x₁,x₂⟩ := w t (by omega) j
    exact ⟨t,o,by omega,.inr ⟨l,by omega,by omega⟩⟩

theorem Carries.unique (d : Center.Edge x z) (u : Carries x a) (v : Carries x b) :
    a=b := by
  have l : ¬a<b := fun h => twoClocks d h u v
  have r : ¬b<a := fun h => twoClocks d h v u
  omega

theorem Carries.absolute {A : Nat} (u : Carries (frame x A) a) :
    Carries x (a+↑A) := by
  obtain ⟨f,p,W,T,m,r,hp,c⟩ := u
  refine ⟨f,p,W+A,A+T,m,r,hp,?_⟩
  intro t l y
  have j := c (t-A) (by omega)
  rw [translate,translate,show A+(t-A+p)=t+p by omega,show A+(t-A)=t by omega] at j
  obtain ⟨k,v,w⟩ := j y
  exact ⟨k,by omega,by omega⟩

end Rule30.TrackHeartbeat
