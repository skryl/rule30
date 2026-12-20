import Rule30.LampStopMeterReturnWest

/-!
Prehistory of the clock. In every temporal phase each spatial period
contains 010. This forces one predecessor high and therefore determines
the entire predecessor segment farther west, independently of the
material just to its east.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxHeartbeats 14000000

namespace Field.Machine.Finite.Beacon.Landing

variable {x y : Row} {j : Int} {t u : Nat}

def motif (x : Row) (j : Int) := x j=false ∧ x (j+1)=true ∧ x (j+2)=false

private def point (t : Nat) := ([4,6,1,7,19,3][t%6]?.getD 0+4*(t/6))%20

theorem repeats (t : Nat) (j : Int) : ∃k : Int,0≤k ∧ k<20 ∧ motif (run wallpaper t) (j+k) := by
  have a : ∀s : Fin 30,
      picture (point s) s=false ∧ picture ((point s+19)%20) s=true ∧ picture ((point s+18)%20) s=false := by
    decide +kernel
  let r : Fin 20 := ⟨point (t%30),Nat.mod_lt _ (by decide)⟩
  obtain ⟨p,q,z⟩ := a ⟨t%30,by omega⟩
  let k := (-j-↑r.val)%20
  refine ⟨k,by unfold k;omega,by unfold k;omega,?_⟩
  rw [motif,passive,passive,passive,periodic,periodic _ t,periodic _ t]
  have l : (-(j+k)%20).toNat%20=r.val := by unfold k;omega
  have b : (-(j+k+1)%20).toNat%20=(r.val+19)%20 := by unfold k;omega
  have c : (-(j+k+2)%20).toNat%20=(r.val+18)%20 := by unfold k;omega
  rw [l,b,c]
  exact ⟨p,q,z⟩

theorem force (h : motif (Rule30.step x) j) : x (j-1)=true := by
  have a : ∀a b c d e : Bool,localRule a b c=false →
      localRule b c d=true → localRule c d e=false → a=true := by decide
  unfold motif Rule30.step at h
  rw [show j+1-1=j by omega,show j+1+1=j+2 by omega,
    show j+2-1=j+1 by omega] at h
  exact a _ _ _ _ _ h.1 h.2.1 h.2.2

theorem prior (h : ∀i : Int,j<i → i≤j+23 → run x (t+1) i=run wallpaper (u+1) i) :
    run x t j=run wallpaper u j := by
  obtain ⟨k,l,r,g⟩ := repeats (u+1) (j+2)
  let z := j+2+k
  have p : motif (run x (t+1)) z := by
    rw [motif,h _ (by unfold z;omega) (by unfold z;omega),
      h _ (by unfold z;omega) (by unfold z;omega),
      h _ (by unfold z;omega) (by unfold z;omega)]
    exact g
  rw [run] at p g
  have a : run x t (j+k+1)=true := by
    rw [show j+k+1=z-1 by unfold z;omega]
    exact force p
  have b : run wallpaper u (j+k+1)=true := by
    rw [show j+k+1=j+2+k-1 by omega]
    exact force g
  have q : run x t (j+k)=run wallpaper u (j+k) := by
    have e := h (j+k+1) (by omega) (by omega)
    rw [run,run,Rule30.step,Rule30.step,a,b,localRule,localRule,
      Bool.true_or,Bool.true_or,show j+k+1-1=j+k by omega] at e
    simpa using e
  have v (d : Nat) (s : ↑d≤k) :
      run x t (j+k-↑d)=run wallpaper u (j+k-↑d) ∧
      run x t (j+k-↑d+1)=run wallpaper u (j+k-↑d+1) := by
    induction d with
    | zero => simpa only [Int.natCast_zero,Int.sub_zero] using And.intro q (a.trans b.symm)
    | succ d ih =>
      obtain ⟨f,m⟩ := ih (by omega)
      rw [show j+k-↑(d+1:Nat)+1=j+k-↑d by omega]
      have e := h (j+k-↑d) (by omega) (by omega)
      rw [run,run,Rule30.step,Rule30.step,f,m,show j+k-↑d-1=j+k-↑(d+1:Nat) by omega,
        localRule,localRule] at e
      exact ⟨Bool.xor_left_inj.mp e,f⟩
  have e := (v k.toNat (by omega)).1
  rwa [show j+k-↑k.toNat=j by omega] at e

theorem reverse (l : t≤u) (a : 0≤j) (b : j≤23*↑t)
    (h : ∀z : Int,0≤z → z≤23*↑u → run x u z=wallpaper z) :
    run x t j=run wallpaper (29*u+t) j := by
  obtain ⟨d,v⟩ := Nat.exists_eq_add_of_le l
  induction d generalizing t j with
  | zero =>
    rw [show run x t j=wallpaper j by rw [←show u=t by omega];exact h _ a (by omega),passive,periodic,
      show (29*u+t)%30=0 by omega]
    rw [←periodic (t:=0)]
    rfl
  | succ d ih =>
    apply prior
    intro i s e
    rw [Nat.add_assoc]
    exact ih (by omega) (by omega) (by omega) (by omega)

end Field.Machine.Finite.Beacon.Landing
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
