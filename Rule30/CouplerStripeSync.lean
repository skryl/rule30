import Rule30.CouplerStripeLaunch

/-! An arbitrary predecessor prefix can be fixed by output sites
strictly farther east. The alternating guard has length 3t+1. -/
namespace Rule30.Coupler.Stripe
open Center.Reverse (word short)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 460000
set_option Elab.async false

variable {x y z : Row} {a b i : Int} {m n t : Nat}

theorem pair (e : Match (step x) z (b+1) 4) (h : Alt z) (l : z b=false) :
    x b=z b ∧ x (b+1)=z (b+1) := by
  refine ⟨recover h e,?_⟩
  have q := e (b+1) (by omega) (by omega)
  rw [step,Int.add_sub_cancel,recover h e,l,h b,l] at q
  have r := e (b+2) (by omega) (by omega)
  rw [step,show b+2-1=b+1 by omega,h.two,l] at r
  rw [h b,l]
  rw [show b+1+1=b+2 by omega] at q
  cases f : x (b+1) <;> cases g : x (b+2) <;> cases j : x (b+2+1) <;>
    rw [f,g] at q <;> rw [f,g,j] at r <;> first | rfl | contradiction

theorem retreatOne (h : Alt z) (l : z (a+↑m)=false) (u : Tail y z (a+↑m))
    (e : Match (step x) (step y) (a+1) (m+4)) : Match x y a (m+2) := by
  have q : Match (step x) z (a+↑m+1) 4 := fun i r j =>
    (e i (by omega) (by omega)).trans ((shift h).mpr u i r)
  obtain ⟨f,g⟩ := pair q h l
  exact backMatch (fun j r v => e j r (by omega) : Match (step x) (step y) (a+1) m)
    (f.trans (u _ (by omega)).symm) (g.trans (u _ (by omega)).symm)

theorem synced (h : Alt z) (l : z (a+↑m)=false) (u : Tail y z (a+↑m))
    (e : Match (run x t) (run y t) (a+↑t) (m+3*t+1)) : Match x y a (m+1) := by
  induction t generalizing x y a m with
  | zero => simpa [run] using e
  | succ t ih =>
    rw [Nat.add_comm t 1,run_add,run_add,
      show a+↑(1+t:Nat)=a+1+↑t by omega,
      show m+3*(1+t)+1=m+3+3*t+1 by omega] at e
    have f : Tail (step y) z (a+1+↑(m+3:Nat)) :=
      fun i r => (shift h).mpr u i (by omega)
    have r : z (a+1+↑(m+3:Nat))=false := by
      rw [show a+1+↑(m+3:Nat)=a+↑m+4 by omega,h.four,l]
    have d := ih r f e
    exact fun i g s => retreatOne h l u d i g (by omega)

theorem force (a : Int) (m t : Nat) (y : Row) :
    ∃w,∀x,Match (run x t) w (a+↑t) (m+3*t+1) → Match x y a m := by
  let u := bg (a+↑m)
  let v := fun i => if i<a+↑m then y i else u i
  refine ⟨run v t,?_⟩
  intro x g
  have s := synced (even (a+↑m)) (by simp [bg]) (y:=v) (m:=m)
    (fun i l => if_neg (by omega)) g
  intro i e l
  rw [s i e (by omega),show v i=y i from if_pos l]

end Rule30.Coupler.Stripe
