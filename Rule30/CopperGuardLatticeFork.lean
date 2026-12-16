import Rule30.CopperGuardLatticeLoop

/-! A finite inverse-lift graph has to carry arbitrary binary
choices. At a single vertex, two closed walks have equal length
but project to opposite bits at one fixed interior offset. -/
namespace Rule30.Copper.GuardLattice
open Coupler.Wicket
open Coupler.Wicket.Dual (Digit cell combine target trace pass)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option maxHeartbeats 560000
set_option Elab.async false


variable {m n : Nat} {g : Graph (Fin m)} {v w : Nat → Fin m}

def Fork (g : Graph (Fin m)) (u : Fin m) (n p : Nat) (f : Bool → Nat → Fin m) :=
  p<n ∧ ∀b,Walk g.east (f b) ∧ f b 0=u ∧ f b n=u ∧ cell (g.code (f b p))=b

theorem doubling (h : Walk g.east v) (e : v n=v 0) (l : stride m<n)
    (y : cell (g.code (v (stride m)))≠cell (g.code (v 0))) :
    ∃f,Fork g (v 0) (n+stride m) (stride m) f := by
  obtain ⟨z,r,q,u⟩ := common h (by omega) e
  let p := stride m
  let a := follow z p v
  let b := follow v n z
  have av : Walk g.east a := r.append h (u.trans q)
  have bv : Walk g.east b := h.append r (e.trans q.symm)
  have a0 : a 0=v 0 := (beginning (u.trans q)).trans q
  have b0 : b 0=v 0 := beginning (e.trans q.symm)
  have a1 : a (n+p)=v 0 := by simp [a,follow,e,show ¬n+p<p by omega]
  have b1 : b (n+p)=v 0 := by
    rw [show b (n+p)=z p by unfold b;rw [follow,if_neg (by omega),show n+p-n=p by omega]]
    exact u.trans q
  have ap : a p=v 0 := by simp [a,follow]
  have bp : b p=v p := if_pos l
  let f := fun c => if c=cell (g.code (v 0)) then a else b
  refine ⟨f,by omega,?_⟩
  intro c
  dsimp only [f]
  split
  next d => exact ⟨av,a0,a1,by rw [show a (stride m)=v 0 from ap,d]⟩
  next d =>
    refine ⟨bv,b0,b1,?_⟩
    rw [show b (stride m)=v (stride m) from bp]
    cases x : cell (g.code (v 0)) <;> cases z : cell (g.code (v (stride m))) <;>
      cases c <;> simp_all

theorem Installation.fork (h : Installation g v w) :
    ∃t z d n f,Walk g.east z ∧ z 0=w t ∧ Fork g (z d) n (stride m) f := by
  obtain ⟨t,u,hits⟩ := h.many (positive m) m 0
  obtain ⟨z,r,e,b⟩ := h.grid 0 t
  obtain ⟨i,j,l,a,s⟩ := Cascade.duplicate m (fun i => (z (u i)).val)
    (fun i => (z (u i)).isLt)
  have y := (hits i (by omega)).1
  rw [b.2,b.2] at y
  have q := (hits j a).2 i l
  let v := fun k => z (u i+k)
  have f : v (u j-u i)=v 0 := by
    dsimp only [v]
    rw [show u i+(u j-u i)=u j by omega]
    exact Fin.ext s.symm
  obtain ⟨g,d⟩ := doubling (r.from (u i)) f (by omega) y
  exact ⟨t,z,u i,_,g,r,e,d⟩

end Rule30.Copper.GuardLattice
