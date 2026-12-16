import Rule30.TrackFrontDecisionStep

namespace Rule30.TrackFront.Decision
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseTrack.Splice (pack cover drive)
open Center.Reverse (word short)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 480000

variable {x : Row} {q a b p : Int} {n w j y z : Nat}

theorem refineNext (x : Row) (e : p%143=(q+a)%143)
    (r : a-1+↑j=b) (c : Prefix (code x (a-1)) n y)
    (u : n≤17) :
    measure x (q+39) b ≤
      readRank (n-(j+4)) (root (p+38+↑j) (suffix x b).val)
        (fun k => y.testBit (j+4+k)) := by
  have d := (setup x (q+39) b).2
  have m : (↑(base (q+39+b)).val:Int)%143=(q+39+b)%143 := by rw [residue];omega
  rw [show root (p+38+↑j) (suffix x b).val=root (q+39+b) (suffix x b).val by
    unfold root;rw [show (p+38+↑j)%143=(q+39+b)%143 by omega]]
  have f : root (base (q+39+b)).val (suffix x b).val=root (q+39+b) (suffix x b).val :=
    by unfold root;rw [m]
  rw [f] at d
  apply refineRank d (by omega)
  intro t l
  rw [←c _ (by omega),code,tail,code]
  congr 1;omega

theorem lower (h : Spot x q a) (g : Spot (step x) (q+39) b)
    (nt : ¬Terminal x q a)
    (eq : a+mark x q a=b+mark (step x) (q+39) b) :
    measure (step x) (q+39) b < measure x q a := by
  let p : Int := (base (q+a)).val
  have e : p%143=(q+a)%143 := by unfold p;rw [residue];omega
  have h₁ := setup x q a
  have d := h₁.2
  have r₁ : root p (suffix x a).val=root (q+a) (suffix x a).val := by
    unfold root;rw [e]
  rw [r₁] at d
  obtain ⟨n,w,f,u,c,v⟩ := visit d (firstFour h e)
  have h₂ := payment x a (q:=q) e
  have h₃ := range h
  have h₄ := range g
  have h₅ : mark x q a<16 := Int.lt_of_not_ge fun z => nt (.inl z)
  rcases v with l|l|l
  · change 16≤charge p (suffix x a).val at l
    omega
  · exact False.elim (nt (stops h e c f l))
  have t : a-1≤b := by
    have s := g
    unfold Spot at s
    rw [show q+39+b=q+a+39+(b-a) by omega] at s
    exact Edge.lower h s
  let j : Nat := (b-a+1).toNat
  have r : a-1+↑j=b := by unfold j;omega
  have k : j<15 := by omega
  have z := prediction h e c
  have a₁ := enters g e r k z
  have a₂ := l ⟨j,k⟩ a₁ (suffix (step x) b)
  have a₃ := payment (step x) b (q:=q+39) (p:=p+38+↑j) (by omega)
  have a₄ : j+charge (p+38+↑j) (suffix (step x) b).val=
      charge p (suffix x a).val+1 := by omega
  exact Nat.lt_of_le_of_lt (refineNext (step x) e r z u) (a₂ (follows r z) a₄)

end Rule30.TrackFront.Decision
