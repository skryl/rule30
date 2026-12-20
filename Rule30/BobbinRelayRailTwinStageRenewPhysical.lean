import Rule30.BobbinRelayRailTwinStageRenewStock

/-!
Every step is a positive-time physical transition. At any command
boundary, one diagnostic edit controls the next raw contact while
preserving the same remaining program. An ultimately periodic stream
has the same western exterior for all four operand choices.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Renew
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

theorem loop (p q : Bool) (f : Program) (k j : Nat) (hk : 0<k) :
    let x := steps (source p q f k) (time k j)
    x (ray k j)=value f (p && q) j ∧ drop x (ray k j+1)=stock f k j := by
  induction j with
  | zero => exact entry p q f k
  | succ j ih =>
    have e := execute hk (n:=ray k j) (by unfold ray;omega)
      (ih.2.trans (expose f k j))
    dsimp only at ih ⊢
    rw [show time k (j+1)=time k j+ticks k by unfold time;rw [Nat.mul_succ];omega,
      show ray k (j+1)=ray k j+span k by unfold ray;rw [Nat.mul_succ];omega,steps_add,
      value,←ih.1]
    exact e

theorem signal (p q : Bool) (f : Program) (k j : Nat) (hk : 0<k) :
    Rule30.run (row (source p q f k)) (time k j) (site k j)=value f (p && q) j := by
  have z := (loop p q f k j hk).1
  rw [←run_eq] at z
  simpa only [site,atTime,Cascade.frame,Int.zero_add] using z

theorem diagnostic (p q v : Bool) (f : Program) (k j : Nat) (hk : 0<k) :
    let x := Rec.trial (row (source p q f k)) (time k j) (site k j) v
    Rule30.run x (ticks k) (site k (j+1))=(f j).eval v := by
  let x := source p q f k
  let y := replace (steps x (time k j)) (ray k j) v
  have d : drop y (ray k j+1)=stock f k j := by
    funext i
    change drop (replace _ _ _) _ i=_
    rw [drop,replace,if_neg (by omega)]
    exact congrFun (loop p q f k j hk).2 i
  have h := (execute hk (n:=ray k j) (by unfold ray;omega) (d.trans (expose f k j))).1
  have eq : y (ray k j)=v := by rw [show y=replace _ _ _ from rfl,replace,if_pos rfl]
  rw [eq] at h
  have u : time k (j+1)=time k j+ticks k := by unfold time;rw [Nat.mul_succ];omega
  have z := Rec.placed x (ray k j) (time k j) v (time k (j+1)) (ray k (j+1)) (by omega)
  rw [show time k (j+1)-time k j=ticks k by omega,Rec.edited,run_eq _ (time k j),run_eq] at z
  rw [show ray k j+span k=ray k (j+1) by unfold ray;rw [Nat.mul_succ];omega] at h
  exact z.symm.trans h

theorem common (f : Program) (k j r : Nat) (hk : 0<k) (hr : 0<r)
    (period : ∀i,f (j+r+i)=f (j+i)) :
    ∃m l,0<l ∧ ∀p q,Repeats (source p q f k) m l := by
  have a := (loop true true f k (j+r) hk).2
  have b := (loop true true f k j hk).2
  have t : ray k (j+r)+1=ray k j+1+span k*r := by unfold ray;rw [Nat.mul_add];omega
  have le : time k j≤time k (j+r) := by unfold time;rw [Nat.mul_add];omega
  rw [t,equal period k,←b] at a
  obtain ⟨m,l,hl,_,e⟩ := periodic le (Nat.mul_pos (by unfold span;omega) hr) a
  refine ⟨m+2,l,hl,?_⟩
  intro p q i hi
  have g (s : Nat) (hs : 2≤s) : source p q f k s=source true true f k s := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hs
    exact congrFun (pins p q f k).2.2 t
  rw [g i (by omega),g (i+l) (by omega),e i (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Renew
