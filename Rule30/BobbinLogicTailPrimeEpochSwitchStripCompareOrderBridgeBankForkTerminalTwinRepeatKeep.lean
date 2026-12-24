import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatFinite

/-! If the passive bit is zero, the short address is a second
independent memory slot. Every hold preserves it exactly across
the entire command and observation window. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
open Carrier (ray Agree)

theorem neutral (t : Nat) : pulse none t=port (tape low) t := by
  rw [pulse]
  split
  · have h : word (marker none false) 0 58287=word low 0 58287 := by decide +kernel
    have g := same h
    rw [physical _ 0,physical _ 0,evolve,evolve] at g
    rw [port,port,starts,g.after t _ (by decide),g.after t _ (by decide)]
  rename_i h
  have f (k : Nat) (l : k<87867) : ray (tape low) (t-32) k=ray (tape low) t k := by
    have a := period (verify _ _ _ (accepted false)) k 2 (t-32) l
    rw [show t-32+16*2=t by omega] at a
    exact a.symm
  exact Prod.ext (f 58271 (by decide)) (f 58272 (by decide))

theorem againLow (t : Nat) : ray (tape low) (t+16) 87867=(!ray (tape low) t 87867) := by
  induction t with
  | zero => exact differ false
  | succ t ih =>
    have g (k : Nat) (l : k<87867) : ray (tape low) (t+16) k=ray (tape low) t k :=
      period (verify _ _ _ (accepted false)) _ 1 _ l
    have a : ray (tape low) t 87866=false := guard false t
    have b : ray (tape low) (t+16) 87866=false := guard false (t+16)
    have c : ray (tape low) (t+16) 87865=ray (tape low) t 87865 := g 87865 (by decide)
    rw [show t+1+16=t+16+1 by omega,Carrier.advance _ (t+16),Carrier.advance _ t 87867,
      show (87867:Int)-2=87865 by decide,show (87867:Int)-1=87866 by decide,
      c,a,b,ih]
    exact (show ∀a b : Bool,localRule a false (!b)=(!localRule a false b) by decide) _ _

theorem cycleLow (k : Nat) : ray (tape low) (32*k) 87867=false := by
  induction k with
  | zero =>
    have h : (evolve low 0).testBit 87867=false := by decide +kernel
    exact (atRay low 0 87867).trans h
  | succ k ih =>
    rw [show 32*(k+1)=32*k+16+16 by omega,againLow,againLow,Bool.not_not,ih]

variable {x : Row} {d : Bool}

theorem matchesLow (h : loaded x false) (e : deposit x d) (p : receives x none)
    (t : Nat) (z : t≤span) : zone (ray x t) (ray (tape low) t) 87866 := by
  apply step
  · intro i l r
    by_cases a : i≤58287
    · exact h i l a
    exact e.1 i (by omega) r
  exact fun u l => (p u (by omega)).trans (neutral u)

theorem raw (h : loaded x false) (e : deposit x d) (p : receives x none)
    (t : Nat) (z : t≤span) :
    ray x t 87867=(ray (tape low) t 87867 ^^ d) := by
  induction t with
  | zero =>
    have y : ray x 0 87867=d := e.2
    rw [y,show ray (tape low) 0 87867=false from cycleLow 0,Bool.false_xor]
  | succ t ih =>
    have w := matchesLow h e p t (by omega)
    have a : ray (tape low) t 87866=false := guard false t
    rw [Carrier.advance x t 87867,Carrier.advance (tape low) t 87867,
      show (87867:Int)-2=87865 by decide,show (87867:Int)-1=87866 by decide,
      w 87865 (by decide) (by decide),w 87866 (by decide) (by decide),a,ih (by omega),
      localRule,localRule,Bool.false_or,Bool.false_or,Bool.xor_assoc]

theorem unchanged (h : loaded x false) (e : deposit x d) (p : receives x none) :
    ray x span 87867=d := by
  rw [raw h e p span (Nat.le_refl _),show ray (tape low) span 87867=false from cycleLow 85527,
    Bool.false_xor]

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat
