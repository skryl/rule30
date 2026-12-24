import Rule30.CouplerStripeSwitchTripleGate
import Rule30.CouplerStripeSwitchTowerResult

/-! The same computation chooses the first failure of a
seven-tick return, then starts all higher controllers on that orbit. -/
namespace Rule30.WriteChain.Switch.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
open Tower (Live Mark pos ready span settles)

theorem marked (m : Input) : Mark (field m) (port m) 294 7 := by
  have a := firstBreak m
  have v : ray (field m) (294+7+7) (port m)≠ray (field m) (294+7) (port m) := by
    rw [show 294+7+7=294+14 by decide,cycle m _ (range m).2]
    exact Ne.symm a.2
  have r : Clock.Returns (field m) (port m-1) 294 7 := a.1
  have z := Tower.promote r (by decide) (by rw [Int.sub_add_cancel];exact v)
  rwa [Int.sub_add_cancel] at z

theorem live (m : Input) : Live (field m) (port m) := by
  have g := marked m
  exact ⟨⟨by decide,g.prior.later (by decide),fun _ l => g.flip _ (by omega)⟩,
    by have a:=range m;omega,fun _ l => given m _ (by omega)⟩

theorem first (m : Input) (t : Nat) (a : 294≤t) :
    Break (field m) (port m) t := by
  have e := marked m
  exact ⟨e.prior.later a,by rw [e.flip t a];exact (show ∀x : Bool,(!x)≠x by decide) _⟩

theorem full (m : Input) (k : Int) (p : Nat) :
    ∃n,0<n ∧ k<pos (field m) (port m) n ∧ p<span n ∧
      Quartet.Engine (field m) (ready (field m) (port m) n)
        (pos (field m) (port m) n) (span n) :=
  (live m).large k p

theorem free (m n : Input) (j : Int) (a : j≠188) (b : j≠189) (c : j≠232)
    (d : j≠233) (e : j≠279) (f : j≠280) : field m j=field n j := by
  by_cases l : j<140
  · rw [field,field,if_pos l,if_pos l]
  rw [field,field,if_neg l,if_neg l]
  simp only [load,Nat.testBit_or,Nat.testBit_shiftLeft,single]
  have z (i : Nat) (q : Bool) (w : j≠140+↑i) :
      (decide (i≤(j-140).toNat) && (decide ((j-140).toNat-i=0) && q))=false := by
    by_cases a : i≤(j-140).toNat
    · rw [decide_eq_false (show ¬(j-140).toNat-i=0 by omega)];simp
    rw [decide_eq_false a];simp
  simp only [z 48 _ (by omega),z 49 _ (by omega),z 92 _ (by omega),z 93 _ (by omega),
    z 139 _ (by omega),z 140 _ (by omega)]

end Rule30.WriteChain.Switch.Triple
