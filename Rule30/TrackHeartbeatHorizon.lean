import Rule30.TrackHeartbeatKept

namespace Rule30.TrackHeartbeat
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false

/-! An explicit bound on witnessing a mismatch at one of two
sites. The second sample is inside the bound. -/

open Center.Reverse (word short)
open Center (word_bit)

variable {x : Row} {a b z : Int} {p q T H : Nat}

theorem overlap (hp : 0<p) (hq : 0<q)
    (u : Kept x a p T H) (v : Kept x b q T H) :
    ∃s t,T≤s ∧ s<t ∧ t≤limit a b (p*q) T ∧ ∀i,a≤i → i≤b → Agree x s t H i := by
  let w := width a b
  let f := fun j => word (run x (T+p*q*j)) (a+1) w
  obtain ⟨i,j,h,k,e⟩ := Cascade.duplicate (2^w) f (fun n => short ..)
  refine ⟨T+p*q*i,T+p*q*j,Nat.le_add_right ..,
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos hp hq)) _,
    Nat.add_le_add_left (Nat.mul_le_mul_left _ k) _,?_⟩
  have r : Agree x (T+p*q*i) (T+p*q*j) H b := by
    rw [Nat.mul_comm p q]
    exact v.lock p h
  apply inside (u.lock q h) r
  intro d m n
  let y := (d-(a+1)).toNat
  have o : y<w := by unfold y w width;omega
  have t := congrArg (fun z : Nat => z.testBit y) e
  simp only [f,word_bit _ _ o] at t
  rwa [show a+1+↑y=d by unfold y;omega] at t

def horizon (a b z : Int) (p q T : Nat) :=
  (2*(limit a b (p*q) (max T (z-b).toNat):Int)+b-1-z).toNat

theorem impossible (d : Center.Edge x z) (l : a<b) (hp : 0<p) (hq : 0<q)
    (u : Kept x a p T (horizon a b z p q T))
    (v : Kept x b q T (horizon a b z p q T)) : False := by
  let T' := max T (z-b).toNat
  let H := horizon a b z p q T
  have f : Kept x a p T' H := fun k e => u _ (by unfold T' at e;omega)
  have g : Kept x b q T' H := fun k e => v _ (by unfold T' at e;omega)
  obtain ⟨s,t,m,n,k,w⟩ := overlap hp hq f g
  let r := (b-1-(z-↑t)).toNat
  have h : t+r≤H := by unfold H horizon r;unfold T' at *;omega
  have e : run x s (b-1-↑r)=run x t (b-1-↑r) := by
    apply Center.recover
    intro j y
    rw [←run_add,←run_add]
    exact ⟨w b (by omega) (by omega) j (by omega),w (b-1) (by omega) (by omega) j (by omega)⟩
  rw [show b-1-↑r=z-↑t by unfold r;unfold T' at m;omega,
    (d.after s).2 _ (by omega),(d.after t).1] at e
  contradiction

def Miss (x : Row) (i : Int) (p T H : Nat) :=
  ∃ t, T≤t ∧ t+p≤H ∧ run x (t+p) i≠run x t i

theorem keeps {i : Int} (u : ¬Miss x i p T H) : Kept x i p T H :=
  fun t l r => Classical.byContradiction fun ne => u ⟨t,l,r,ne⟩

theorem mismatch (d : Center.Edge x z) (l : a<b) (hp : 0<p) (hq : 0<q) :
    Miss x a p T (horizon a b z p q T) ∨ Miss x b q T (horizon a b z p q T) := by
  by_cases u : Miss x a p T (horizon a b z p q T)
  · exact .inl u
  exact .inr (Classical.byContradiction fun v => impossible d l hp hq (keeps u) (keeps v))

theorem Miss.atFrame {A N : Nat} {i : Int} (s : A+N≤T) (m : Miss x (i+↑A) p T H) :
    Miss (frame x A) i p N (H-A) := by
  obtain ⟨t,u,v,w⟩ := m
  refine ⟨t-A,by omega,by omega,?_⟩
  rw [translate,translate,show A+(t-A+p)=t+p by omega,show A+(t-A)=t by omega]
  exact w

theorem twoStarts (d : Center.Edge x z) {A B : Nat} (s : A<B)
    (hp : 0<p) (hq : 0<q) (i : Int) (N M : Nat) :
    let H := horizon (i+↑A) (i+↑B) z p q (max (A+N) (B+M))
    Miss (frame x A) i p N (H-A) ∨ Miss (frame x B) i q M (H-B) := by
  dsimp
  cases mismatch (T:=max (A+N) (B+M)) (a:=i+↑A) (b:=i+↑B) d (by omega) hp hq with
  | inl h => exact .inl (h.atFrame (by omega))
  | inr h => exact .inr (h.atFrame (by omega))

end Rule30.TrackHeartbeat
