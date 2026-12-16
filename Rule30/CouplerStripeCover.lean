import Rule30.CouplerStripeSync
import Rule30.CouplerStripeLimit

/-! Exact sharpness of the synchronized cone and a restriction on
backward return methods for waiting at any fixed station. -/
namespace Rule30.Coupler.Stripe
open Center.Reverse (word short)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y z : Row} {a b i : Int} {m n t : Nat}

theorem sharp (a : Int) (m t : Nat) :
    ∃x z,Alt z ∧ z (a+↑m)=false ∧
      Match (run x t) (run z t) (a+↑t) (m+3*t) ∧ ¬Match x z a (m+1) := by
  let b := a+↑m
  have f := even b
  have fixed (k : Nat) : run (bg b) k=bg b := by
    induction k with
    | zero => rfl
    | succ k ih => rw [run,ih,f.stable]
  refine ⟨launch b t,bg b,f,by simp [bg,b],?_,?_⟩
  · rw [fixed]
    exact fun i _ g => (through b (Nat.le_refl t)).first.1 i (by unfold b;omega)
  intro bad
  have v := (through b (show 0≤t by omega)).first.2
  simp only [run,Int.natCast_zero,Int.mul_zero,Int.add_zero] at v
  exact v (bad b (by unfold b;omega) (by unfold b;omega))

def Cylinder (P : Row → Prop) := ∃x b,P x ∧ ∀y,(∀i<b,y i=x i) → P y
def Returns (P : Row → Prop) := ∀x,P x → ∃t : Nat,0<t ∧ ∃y,P y ∧ run y t=x

variable {P : Row → Prop}

theorem deeper (r : Returns P) (p : P x) (m : Nat) :
    ∃t : Nat,m≤t ∧ ∃y,P y ∧ run y t=x := by
  induction m with
  | zero => exact ⟨0,by decide,x,p,rfl⟩
  | succ m ih =>
    obtain ⟨t,b,y,g,e⟩ := ih
    obtain ⟨u,v,z,h,d⟩ := r y g
    exact ⟨u+t,by omega,z,h,by rw [run_add,d,e]⟩

theorem varying (c : Cylinder P) (h : Alt z)
    (d : ∀x,P x → ¬Tail x z a) : ¬Returns P := by
  obtain ⟨x,b,_,g⟩ := c
  let y := fun i => if i<b then x i else z i
  have w : P y := g _ (fun i l => if_pos l)
  intro r
  obtain ⟨t,l,u,v,f⟩ := deeper r w (b-a).toNat
  have e : Tail (run u t) z b := by
    rw [f];exact fun i j => if_neg (by omega)
  exact d u v (fun i j => pulls h e i (by omega))

theorem anchored (c : Cylinder P) (q : Bool) (d : ∀x,P x → x a=q) : ¬Returns P := by
  let j := if q then a else a-1
  apply varying (a:=a) c (even j)
  intro x p u
  have e := u a (by omega)
  rw [d x p,bg] at e
  cases q <;> simp [j] at e <;> omega

theorem constant (c : Cylinder P) (d : ∀x,P x → ¬Match x y a m) (e : 0<t) :
    ¬∀x,P x → ∃z,P z ∧ run z t=x := by
  obtain ⟨x,b,_,g⟩ := c
  intro r
  have power (k : Nat) (v : Row) (p : P v) : ∃u,P u ∧ run u (t*k)=v := by
    induction k generalizing v with
    | zero => exact ⟨v,p,by rw [Nat.mul_zero,run]⟩
    | succ k ih =>
      obtain ⟨q,l,z⟩ := r v p
      obtain ⟨u,s,f⟩ := ih q l
      exact ⟨u,s,by rw [Nat.mul_succ,run_add,f,z]⟩
  let k := (b-a).toNat
  have h : k≤t*k := Nat.le_mul_of_pos_left k e
  obtain ⟨w,s⟩ := force a m (t*k) y
  let v := fun i => if i<b then x i else w i
  obtain ⟨u,p,l⟩ := power k v (g v (fun i d => if_pos d))
  apply d u p
  apply s
  rw [l]
  exact fun i r _ => if_neg (by unfold k at h r;omega)

end Rule30.Coupler.Stripe
