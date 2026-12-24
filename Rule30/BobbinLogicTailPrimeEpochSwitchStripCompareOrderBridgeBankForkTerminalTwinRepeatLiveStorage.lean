import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinRepeatLiveContact

/-! The initially computed NOR stays readable on every tick,
including during every physical complement. Coincident data
at one tick would force coincident reads at the next release. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
open Carrier (ray Agree)

variable {a b c d : Bool} {e f : Row}

theorem firstWest (a b c d : Bool) (e f : Row) :
    Agree 58286 (ray (pins c d e) 3) (ray (pins a b f) 3) := by
  have l : Agree 58272 (pins c d e) (pins a b f) := by
    intro i h
    rw [pins,pins,if_pos h,if_pos h]
  intro i r
  by_cases z : i≤58272
  · exact l.after 3 _ z
  rw [first c d e 3 (by decide) _ (by omega) (by omega),
    first a b f 3 (by decide) _ (by omega) (by omega),
    (prepared false false c d).lower _ r,(prepared false false a b).lower _ r]

theorem west (a b c d : Bool) (e f : Row) (t : Nat) (l : 3≤t) :
    Agree 58286 (ray (pins c d e) t) (ray (pins a b f) t) := by
  rw [show t=3+(t-3) by omega,Carrier.add,Carrier.add]
  exact (firstWest _ _ _ _ _ _).after _

theorem forward (t u : Nat) (l : 3≤t) (g : t≤u)
    (s : ray (pins c d e) t 58287=ray (pins a b f) t 58287) :
    ray (pins c d e) u 58287=ray (pins a b f) u 58287 := by
  have v : Agree 58287 (ray (pins c d e) t) (ray (pins a b f) t) := by
    intro i h
    by_cases z : i=58287
    · rwa [z]
    exact west _ _ _ _ _ _ _ l _ (by omega)
  rw [show u=t+(u-t) by omega,Carrier.add,Carrier.add]
  exact v.after _ _ (by decide)

theorem readable (t : Nat) (l : 3≤t) :
    ray (pins c d e) t 58287=ray (pins a b f) t 58287 ↔ nor c d=nor a b := by
  constructor
  · intro h
    have u : t≤span*t+32 := by rw [duration];omega
    have v : release (pins c d e) t 58287=release (pins a b f) t 58287 :=
      forward _ _ l u h
    rw [read (every c d e t),read (every a b f t),stored,stored] at v
    split at v
    · exact v
    exact Bool.not_inj v
  intro h
  exact forward _ _ (Nat.le_refl 3) l (by rw [initialGate,initialGate,h])

theorem raw (c d : Bool) (e : Row) (t : Nat) (l : 3≤t) :
    ray (pins c d e) t 58287=(ray (pins true true e) t 58287 ^^ nor c d) := by
  have v : ray (pins c d e) t 58287=ray (pins true true e) t 58287 ↔ nor c d=false :=
    readable t l
  exact (show ∀u v w : Bool,(u=v ↔ w=false) → u=(v ^^ w) by decide) _ _ _ v

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live
