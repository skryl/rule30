import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatPeriodic

/-! A second independent input at the short address. The
command source never depends on either input bit. A cyclic
program uses fixed periodic backgrounds. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
open Carrier (ray Agree)

def seed (p : Program) (q d : Bool) : Row := fun j =>
  if j≤58287 then initial (signal p) q j
  else if j≤87866 then tape low j else decide (j=87867) && d

def deposit (x : Row) (d : Bool) :=
  (∀j : Int,58288≤j → j≤87866 → x j=tape low j) ∧ x 87867=d

theorem lower (p : Program) (q d : Bool) :
    Agree 58287 (seed p q d) (initial (signal p) q) :=
  fun i l => by rw [seed,if_pos l]

theorem placed (p : Program) (q d : Bool) : loaded (seed p q d) q ∧ deposit (seed p q d) d := by
  refine ⟨fun i l h => (lower p q d _ h).trans (loadedAt (signal p) q i l h),?_,rfl⟩
  intro j a b
  rw [seed,if_neg (by omega),if_pos b]

theorem east (p : Program) (q d : Bool) (j : Int) (l : 87867<j) : seed p q d j=false := by
  rw [seed,if_neg (by omega),if_neg (by omega),decide_eq_false (by omega),Bool.false_and]

theorem pins (p : Program) (q d : Bool) (j : Int) (g : j≠58287) (l : j≠87867) :
    seed p q d j=seed p false false j := by
  simp only [seed,decide_eq_false l,Bool.false_and]
  split
  · cases q
    · rfl
    exact (uniquePin (signal p) j g).symm
  rfl

theorem generated (p : Program) (q d : Bool) (t : Nat) :
    port (seed p q d) t=signal p t := by
  rw [port,(lower p q d).after t 58271 (by decide),(lower p q d).after t 58272 (by decide)]
  exact produced _ _ _

theorem orbit (p : Program) (q d : Bool) (n : Nat) : Visit (seed p q d) p q n :=
  visit (placed p q d).1 (k:=n+1) (fun t _ => generated _ _ _ t) (Nat.lt_succ_self n)

theorem common {p : Program} {k : Nat} (l : 0<k) (a : ∀n : Nat,p (n+k)=p n) :
    ∃u v : Nat,0<v ∧ u+v≤2^(2*(span*k)) ∧
      ∀q d : Bool,∀j : Int,j≤58272-↑u → seed p q d (j-↑v)=seed p q d j := by
  obtain ⟨u,v,h,b,e⟩ := periodic l a
  refine ⟨u,v,h,b,?_⟩
  intro q d j g
  rw [seed,seed,if_pos (by omega),if_pos (by omega),e q j g]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
