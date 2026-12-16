import Rule30.CouplerStripeFinite

/-! Project a gate that may depend on an entire western half-line.
An unrestricted eastern suffix blocks inverse coverage even when the
gate travels exactly at queue speed. -/
namespace Rule30.Coupler.Stripe
open Center.Reverse (word short)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y z : Row} {a b i : Int} {m n t : Nat}

def Free (P : Row → Prop) (b : Int) := ∀x,P x → ∀y,(∀i<b,y i=x i) → P y
def Seen (P : Row → Prop) (a : Int) (m : Nat) (x : Row) :=
  ∃y,P y ∧ Match x y a m

variable {P : Row → Prop}

theorem window (P : Row → Prop) (a : Int) (m : Nat) : Bounded (Seen P a m) a m := by
  intro u v e
  constructor
  · rintro ⟨y,p,g⟩
    exact ⟨y,p,fun i l d => (e i l d).symm.trans (g i l d)⟩
  rintro ⟨y,p,g⟩
  exact ⟨y,p,fun i l d => (e i l d).trans (g i l d)⟩

theorem splice (g : Free P (a+↑m)) (p : Seen P a m x) :
    ∃y,P y ∧ Tail y x a := by
  obtain ⟨y,d,e⟩ := p
  let z := fun i => if i<a then y i else x i
  refine ⟨z,g y d z ?_,fun i l => if_neg (by omega)⟩
  intro i l
  by_cases j : i<a
  · exact if_pos j
  exact (if_neg j).trans (e i (by omega) l)

theorem reverseSeen (g : Free P (a+↑m)) (r : ∀x,P x → ∃y,P y ∧ ray y t=x) :
    ∀x,Seen P a m (ray x t) → Seen P a m x := by
  intro x p
  let n := m+2*t
  let b := a+↑n
  let v := fun i => if i<b then x i else bg b i
  have e : Match v x a n := fun i _ d => if_pos d
  have d : Seen P a m (ray v t) := (window _ _ _ (cone e)).mpr p
  obtain ⟨u,k,j⟩ := splice g d
  obtain ⟨w,s,f⟩ := r u k
  rw [←f] at j
  have q := synced (x:=w) (y:=v) (a:=a) (t:=t) (m:=n) (even b) (by simp [b,bg])
    (fun _ l => if_neg (by unfold b;omega)) (fun i l _ => by
      have z := j (i-↑t) (by omega)
      simpa only [ray,offset,Int.sub_add_cancel] using z)
  exact ⟨w,s,fun i l z => (e i l (by unfold n;omega)).symm.trans
    (q i l (by unfold n;omega)).symm⟩

theorem forwardSeen (g : Free P (a+↑m)) (r : ∀x,P x → P (ray x t)) :
    ∀x,Seen P a m x → Seen P a m (ray x t) := by
  intro x p
  obtain ⟨y,d,h⟩ := splice g p
  exact ⟨_,r y d,fun i l _ => (rayTail h t i l).symm⟩

theorem edge (g : Free P b) (p : P x) (e : 0<t) (d : ∀z,P z → ¬Match z y a m) :
    ¬(∀u,P u → ∃v,P v ∧ ray v t=u) ∧ ¬(∀u,P u → P (ray u t)) := by
  let k := m+(b-a).toNat
  have h : Free P (a+↑k) := fun u l v z => g u l v (fun i r => z i (by unfold k;omega))
  have w : Seen P a k x := ⟨x,p,fun _ _ _ => rfl⟩
  have q : ¬Seen P a k y := by
    rintro ⟨z,u,j⟩
    exact d z u (fun i l r => (j i l (by unfold k;omega)).symm)
  exact ⟨fun r => q ((uniform (window P a k) (reverseSeen h r) e x y).mp w),
    fun r => q ((uniformForward (window P a k) (forwardSeen h r) e x y).mp w)⟩

end Rule30.Coupler.Stripe
