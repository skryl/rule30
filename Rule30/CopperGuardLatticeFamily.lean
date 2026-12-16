import Rule30.CopperGuardLatticeWeave
import Rule30.CopperGuardLatticePeriod
import Rule30.CopperGuardLatticePhase
/-! Consequence of any successful finite inverse-lift certificate.
A common silent Wicket must tolerate fully independent binary data,
written directly in two fixed spatial blocks. A finite nonblank
input uses fixed periodic exteriors. -/
namespace Rule30.Copper.GuardLattice
open Coupler.Wicket
open Coupler.Wicket.Dual (Digit cell combine target trace pass)
open Rotor.Front.Pair.Compass.Queue.Flare
set_option maxRecDepth 8192
set_option maxHeartbeats 560000
set_option Elab.async false


def Family (a : Int) :=
  ∃d n p o : Nat,p<n ∧ ∃(head : Nat → Bool) (tile : Bool → Nat → Bool)
      (row : (Nat → Bool) → Row),
    (∀b,tile b p=b) ∧
    ∀b,Base (row b) a (2+39*↑o) ∧
      (∀i<d,row b (a+↑i)=head i) ∧
      (∀i j,j<n → row b (a+↑(d+n*i+j))=tile (b i) j) ∧
      (∀i,row b (a+↑(d+n*i+p))=b i) ∧
      (∀k,(∀i≥k,b i=false) → ∀j≥d+n*k,row b (a+↑j)=tile false ((j-d)%n)) ∧
      Ready (run (row b) (warm o+11)) a ∧ ∀j,¬Low (run (row b) (warm o+11)) a j

variable {m : Nat} {g : Graph (Fin m)} {v w : Nat → Fin m}

theorem Installation.family (h : Installation g v w) (a : Int) : Family a := by
  obtain ⟨o,z,d,n,f,r,u,k⟩ := h.fork
  let p := stride m
  let tile := fun b i => cell (g.code (f b i))
  let head := fun i => cell (g.code (z i))
  let row := fun b => load g (build z d n f b) a o
  refine ⟨d,n,p,o,k.1,head,tile,row,fun b => (k.2 b).2.2.2,?_⟩
  intro b
  have y : Matches g (build z d n f b) (row b) a o := mounted g (build z d n f b) a o
  obtain ⟨l,e⟩ := k.load r b
  have q : Fits g w (row b) a o := ⟨h.1,h.2.1,_,l,e.trans u,y⟩
  refine ⟨y.1,?_,?_,?_,?_,q.silent⟩
  · intro i t
    rw [y.2,build,follow,if_pos t]
  · intro i j t
    rw [y.2,build,follow,if_neg (by omega),show d+n*i+j-d=n*i+j by omega,
        weave,Nat.mul_add_div (by omega),Nat.mul_add_mod,Nat.div_eq_of_lt t,
        Nat.add_zero,Nat.mod_eq_of_lt t]
  · intro i
    rw [y.2]
    exact k.literal b i
  intro j t i e
  rw [y.2,k.background b j i t e]

theorem binary (h : Lifts g) (r : Wall g w) (e : ∀j,∃k,g.east j k) (a : Int) :
    Family a := by
  let f := fun j => Classical.choose (e j)
  have u : Installation g (roll f (w 0)) w :=
    ⟨h,r,fun i => Classical.choose_spec (e _),rfl⟩
  exact u.family a

theorem Family.silent {a : Int} (h : Family a) (b : Nat → Bool) :
    ∃x d n s,0<n ∧ 11≤s ∧ s≤21 ∧
      (∀i : Nat,x (a+↑(d+n*i))=b i) ∧
      Ready (run x s) a ∧ ∀j,¬Low (run x s) a j := by
  obtain ⟨d,n,p,o,l,_,_,x,_,v⟩ := h
  obtain ⟨_,_,_,r,_,s⟩ := v b
  refine ⟨x b,d+p,n,warm o+11,by omega,by omega,by unfold warm;omega,?_,s⟩
  intro i
  rw [show d+p+n*i=d+n*i+p by omega,r]

end Rule30.Copper.GuardLattice
