import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainChargedWallSlot

/-! Join the successive slots at exact boundaries. A single finite list of waits and westward moves repeats forever. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Frontier
open Two.Residue Flow.Paths Tag.Return.Needle
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

variable {M : Machine} {G : Nat}

def path (M : Machine) (G : Nat) (v : Int) :=
  v/duration G * widthRay G + rise M G (v/duration G) (v%duration G)

theorem atSlot (h : Fits M G) (q : Int) {r : Int} (l : 0≤r) (u : r<duration G) :
    path M G (r+duration G*q)=q*widthRay G+rise M G q r := by
  have t := ticks h
  have e : r/duration G=0 := by
    have := Int.ediv_nonneg l (Int.le_of_lt t)
    have := (Int.ediv_lt_iff_lt_mul t (a:=r) (b:=1)).mpr (by omega)
    omega
  have a := Int.ediv_add_emod r (duration G)
  rw [e,Int.mul_zero,Int.zero_add] at a
  rw [path,Int.add_mul_ediv_left _ _ (Int.ne_of_gt t),Int.add_mul_emod_self_left,
    e,Int.zero_add,a]

theorem motion (h : Fits M G) (v : Int) :
    1 ≤ path M G (v+1)-path M G v ∧ path M G (v+1)-path M G v ≤ 2 := by
  have t := ticks h
  have e := Int.ediv_add_emod v (duration G)
  have l := Int.emod_nonneg v (Int.ne_of_gt t)
  have r := Int.emod_lt_of_pos v t
  have a := slope h (v/duration G) (show v%duration G≤v%duration G+1 by omega)
  by_cases z : v%duration G+1<duration G
  · rw [show v+1=v%duration G+1+duration G*(v/duration G) by omega,
      atSlot h _ (by omega) z,path]
    omega
  rw [show v%duration G+1=duration G by omega,(corners h _).2.2] at a
  rw [show v+1=0+duration G*(v/duration G+1) by rw [Int.mul_add,Int.mul_one];omega,
    atSlot h _ (by omega) t,(corners h _).1,Int.add_mul,Int.one_mul,path]
  omega

theorem shift (h : Fits M G) (v r : Int) :
    path M G (v+duration G*(slots M*r))=path M G v+(slots M*r)*widthRay G := by
  rw [path,path,Int.add_mul_ediv_left _ _ (Int.ne_of_gt (ticks h)),
    Int.add_mul_emod_self_left,Int.add_mul]
  simp only [rise,turn,cycle]
  omega

theorem strict (h : Fits M G) {u v : Int} (l : u<v) : path M G u < path M G v := by
  have go (k : Nat) : path M G u + ↑k ≤ path M G (u+↑k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have a := motion h (u+↑k)
      rw [Int.natCast_succ,←Int.add_assoc u]
      omega
  have b := go (v-u).toNat
  rw [show u+↑(v-u).toNat=v by omega] at b
  omega

theorem compareTime (h : Fits M G) (u v : Int) :
    path M G u<path M G v ↔ u<v := by
  refine ⟨?_,strict h⟩
  intro a
  rcases Int.lt_trichotomy u v with z|z|z
  · exact z
  · subst v;omega
  have := strict h z
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Charged.Frontier
