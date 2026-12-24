import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatKeep

/-! The two inputs really interact. A high passive bit clears
an initially independent short-address bit. A low passive bit
preserves it through the complete contact. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
open Carrier (ray)

def observe := 32+delay 0

variable {x : Row} {d q : Bool} {c : Command}

theorem active (w : Valid (ray x 32) false 0) :
    ray x span 87867=(!ray x observe 87867) := by
  have h := (firstFlip w).2
  rw [←Carrier.add,←Carrier.add] at h
  exact h

theorem inactive (w : Valid (ray x 32) true 0) : ray x span 87867=false := by
  have h := readAt w 87867 16 (by decide) (by decide) (by decide)
  rw [←Carrier.add,atRay] at h
  exact h.trans (by decide +kernel)

theorem released (w : Valid (ray x 32) false 0) :
    deposit (ray x span) (ray x span 87867) := by
  refine ⟨?_,rfl⟩
  intro i l h
  have f := readAt w i.toNat 16 (by omega) (by change i.toNat<87867;omega) (by decide)
  rw [←Carrier.add] at f
  have g := f.trans (sample false 1 _ (by change i.toNat<87867;omega))
  rw [Int.toNat_of_nonneg (by omega : 0≤i)] at g
  exact g

theorem hold (a : loaded x q) (e : deposit x d) (p : receives x none) :
    ray x span 87867=((!q) && d) := by
  cases q
  · exact unchanged a e p
  exact inactive (window a p)

private theorem truth (q d a b c : Bool) (e : b=((!q) && a)) (h : c=((!q) && !b))
    (r : q=false → d=(!a)) : b=((!q) && !d) ∧ c=((!q) && d) := by
  cases q
  · simp [h,e,r rfl]
  simp [h,e]

theorem interaction (a : loaded x q) (e : deposit x d) (p : receives x none) :
    ray x (observe+1) 87867=((!q) && !d) ∧
    ray x (observe+2) 87867=((!q) && d) ∧
    ray x span 87867=((!q) && d) := by
  have w : Valid (ray x 32) q 0 := window a p
  obtain ⟨b,g,_⟩ := short w
  rw [←Carrier.add,←Carrier.add,←Nat.add_assoc] at b
  rw [←Carrier.add,←Carrier.add,←Nat.add_assoc,←Nat.add_assoc] at g
  have f := hold a e p
  have z : q=false → d=(!ray x (32+delay 0) 87867) := by
    rintro rfl
    exact (unchanged a e p).symm.trans (active w)
  have r := truth _ _ _ _ _ b g z
  exact ⟨r.1,r.2,f⟩

theorem rearmed (h : loaded x q) (s : receives x c) (g : apply c q=false) :
    loaded (ray x span) false ∧ deposit (ray x span) (ray x span 87867) := by
  have e := window h s
  have f := repeatable h s
  rw [g] at e f
  exact ⟨f,released e⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
