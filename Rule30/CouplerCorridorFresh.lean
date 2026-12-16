import Rule30.CouplerCorridorGrow

/-! A missing initial wall, followed by every extension on the same
ordinary orbit. The east is unconstrained. -/
namespace Rule30.Coupler.Corridor
open Rotor.Front.Pair.Compass
open Queue
open Queue.Flare
open Queue.Flare.Resend
open Queue.Flare.Resend.Rise
open Center.Reverse (word)
set_option maxHeartbeats 1800000
set_option Elab.async false

variable {x : Row} {D k t : Nat}

open Key (Index Profile label correction)
open Center.Reverse (short)
open Center (word_bit)
open Quick.Seven.Library.Steer.Back (repair restore)

theorem rising (x : Row) (D t : Nat) (l : t≤length D)
    (i : Int) (r : i<43+8*↑t) :
    run (grow x D) t i=bit (38+i+39*↑t) := by
  obtain ⟨a,j,g,e⟩ := growth x D t l
  have c : -11≤correction j := by unfold correction;repeat' first | split | omega
  have z : Profile (run (run (grow x D) t) (length D-t)) (edge D) 2 := by
    rw [←run_add,Nat.add_sub_of_le l]
    exact target ..
  have w := Back.past z.1
  let d := i-143*(↑(length D)+1)
  rw [g.1 i (by omega),Flare.same (i:=Key.phase j+(i-a)) (j:=Key.phase j+(d-a))
    (by unfold d;omega),←g.1 d (by unfold d;omega),
    w _ (by unfold d edge length at *;omega),show Key.phase 2=37 by decide]
  apply Flare.same
  unfold d edge length
  unfold length at l
  omega

theorem generated (x : Row) (D : Nat) (h : 0<D) :
    Clear (grow x D) (5*D) := by
  intro k t l a b p j v i w
  rw [←run_add]
  by_cases u : t+j≤length D
  · rw [rising _ _ _ u _ (by unfold site;omega)]
    apply Flare.same
    unfold site
    unfold phaseAt at p
    omega
  have z := (target x D).1
  rw [show t+j=length D+(t+j-length D) by omega,run_add,
    z.below _ _ (by unfold edge site length at *;omega),show Key.phase 2=37 by decide]
  apply Flare.same
  unfold phaseAt at p
  unfold edge site length
  unfold length at u
  omega

theorem absent (x : Row) (D k : Nat) (h : 4≤k) (p : Int) :
    ¬Base (grow x D) (site k) p := by
  intro g
  have z : ∃ a, a≤51 ∧ Rim.Boundary (grow x D) a := by
    rcases defect x D with q|q
    · exact ⟨_,by decide,q⟩
    exact ⟨_,by decide,q⟩
  obtain ⟨a,r,q,v,u⟩ := z
  have l : a<site k := by unfold site;omega
  apply u
  rw [g _ l,Flare.same (i:=p+(a-site k)) (j:=p+(a-143-site k)) (by omega),
    ←g _ (by omega),v _ (by omega)]
  exact Flare.same (by omega)

theorem fresh (x : Row) (D k t : Nat) (a : 4≤k) (l : k≤5*D)
    (v : 29*k≤t) (u : t≤40*k) (p : phaseAt k t) :
    (∀ r,¬Base (grow x D) (site k) r) ∧
    Chain (grow x D) 0 k t ∧ Port.Rest (run (grow x D) t) (site k) ∧
    Neutral (run (grow x D) t) k := by
  have g := generated x D (by omega)
  exact ⟨absent x D k a,(g.times l).mpr ⟨v,u,p⟩,g.rest l v u p,g.neutral l v u p⟩

end Rule30.Coupler.Corridor
