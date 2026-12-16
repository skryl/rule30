import Rule30.CouplerStripeEdge

/-! General return displacements. Repeatedly falling strictly behind
queue speed gives a growing separation in the inverse direction. -/
namespace Rule30.Coupler.Stripe
open Center.Reverse (word short)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y z : Row} {a b i : Int} {m n t : Nat}

variable {P : Row → Prop} {d : Int}

def Cover (P : Row → Prop) (t : Nat) (d : Int) :=
  ∀x,P x → ∃y,P y ∧ offset (run y t) d=x

def Slow (P : Row → Prop) :=
  ∀x,P x → ∃t : Nat,∃d : Int,d<↑t ∧ ∃y,P y ∧ offset (run y t) d=x

theorem followed (h : offset (run y t) d=x)
    {u : Nat} {v : Int} (g : offset (run z u) v=y) :
    offset (run z (u+t)) (v+d)=x := by
  rw [←g,offsetRun] at h
  rw [run_add,←h]
  funext i
  simp only [offset]
  congr 1;omega

theorem long (r : Slow P) (p : P x) (k : Nat) :
    ∃t : Nat,∃d : Int,d+↑k≤↑t ∧ ∃y,P y ∧ offset (run y t) d=x := by
  induction k with
  | zero => exact ⟨0,0,by omega,x,p,atZero x⟩
  | succ k ih =>
    obtain ⟨t,d,l,y,q,h⟩ := ih
    obtain ⟨u,v,m,z,g,e⟩ := r _ q
    exact ⟨u+t,v+d,by omega,z,g,followed h e⟩

theorem variableSpeed (c : Cylinder P) (h : ∀x,P x → ∀z,Alt z → ¬Tail x z a) :
    ¬Slow P := by
  obtain ⟨x,b,_,g⟩ := c
  let y := fun i => if i<b then x i else bg b i
  have p := g y (fun i l => if_pos l)
  intro r
  obtain ⟨t,d,l,u,v,f⟩ := long r p (b-a).toNat
  have e : Tail (run u t) (offset (bg b) (-d)) (b+d) := by
    intro i q
    have z := congrFun f (i+(-d))
    rw [offset,show i+(-d)+d=i by omega] at z
    exact z.trans (if_neg (by omega))
  have j : Alt (offset (bg b) (-d)) := by
    intro i
    rw [offset,offset,show i+1+(-d)=i+(-d)+1 by omega,even b _]
  exact h _ v _ j (fun i q => pulls j e i (by omega))

theorem behind (c : Cylinder P) (h : ∀z,P z → ¬Match z y a m) (l : d<↑t) :
    ¬Cover P t d := by
  obtain ⟨x,b,_,g⟩ := c
  intro r
  have power (k : Nat) : ∃u : Nat,∃v : Int,v+↑k≤↑u ∧ Cover P u v := by
    induction k with
    | zero =>
      exact ⟨0,0,by omega,fun x p => ⟨x,p,atZero x⟩⟩
    | succ k ih =>
      obtain ⟨u,v,e,q⟩ := ih
      refine ⟨u+t,v+d,by omega,?_⟩
      intro w p
      obtain ⟨f,p',j⟩ := r w p
      obtain ⟨z,s,f⟩ := q _ p'
      exact ⟨z,s,followed j f⟩
  obtain ⟨u,v,e,q⟩ := power (b-a).toNat
  obtain ⟨w,z⟩ := force a m u y
  let target := fun i => if i<b then x i else w (i+v)
  obtain ⟨f,p,j⟩ := q target (g _ (fun i r => if_pos r))
  apply h f p
  apply z
  intro i l _
  have r := congrFun j (i-v)
  rw [offset,Int.sub_add_cancel] at r
  exact r.trans ((if_neg (by omega)).trans (by rw [Int.sub_add_cancel]))

theorem speed (g : Free P b) (p : P x) (e : 0<t) (d' : d≤↑t)
    (h : ∀z,P z → ¬Match z y a m) : ¬Cover P t d := by
  by_cases l : d=↑t
  · subst d;exact (edge g p e h).1
  exact behind ⟨x,b,p,g x p⟩ h (by omega)

end Rule30.Coupler.Stripe
