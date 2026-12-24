import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightEntry

/-!
Both fronts retain exact bit expressions as they approach one another.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {a : Int} {n : Nat} {u v z r : Bool}

theorem moving (h : Gap x a n u v z r) (t i : Nat) (l : i+2*t<16*n) :
    Rule30.run x t (a+↑t+↑i)=(pairWord u z t).testBit i := by
  have g (j : Nat) (b : j<16*n) : (frontWord u z).testBit j=x (a+↑j) := by
    rw [h _ (by omega),lane,if_pos b]
  rw [show a+↑t+↑i=a+↑i+↑t by omega,←clock _ _ _ _ g t i l,pairTime]

theorem approach (h : Gap x a n u v z r) (t : Nat) (l : t<8*n) :
    Rule30.run x t (a+↑t)=carrier u z t ∧ Rule30.run x t (a+↑t+1)= !u := by
  have g := moving h t 0 (by omega)
  rw [show a+↑t+↑(0:Nat)=a+↑t by omega] at g
  exact ⟨g.trans (pairBits _ _ _).1,(moving h t 1 (by omega)).trans (pairBits _ _ _).2⟩

theorem empty (h : Gap x a n u v z r) (t i : Nat)
    (l : i+2*t<16*n) (b : 2≤i) : Rule30.run x t (a+↑t+↑i)=false := by
  rw [moving h t i l]
  have q : pairWord u z t<4 := by
    unfold pairWord
    cases carrier u z t <;> cases u <;> decide
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le q
    (show 2^2≤2^i from Nat.pow_le_pow_right (by decide) b))

theorem pulseCheck : ∀v r : Bool,∀i : Fin 6,
    (evolve (pulseWord v r <<< 16) 8).testBit i.val=(pulseWord v true).testBit i.val := by
  decide +kernel

theorem wave (h : Gap x a (n+1) u v z r) (b : 0<n) (i : Nat) (l : i<6) :
    Rule30.run x 8 (a+8+↑(16*n+i : Nat))=(pulseWord v true).testBit i := by
  have g (j : Nat) (d : j<22) :
      (pulseWord v r <<< 16).testBit j=x (a+↑(16*n:Nat)+↑j) := by
    rw [Nat.testBit_shiftLeft,show a+↑(16*n:Nat)+↑j=a+↑(16*n+j:Nat) by omega,
      h _ (by omega),lane]
    by_cases e : j<16
    · rw [if_pos (show 16*n+j<16*(n+1) by omega),clear _ _ (by omega),
        decide_eq_false (show ¬16≤j by omega),Bool.false_and]
    rw [if_neg (show ¬16*n+j<16*(n+1) by omega),decide_eq_true (show 16≤j by omega),
      Bool.true_and,show 16*n+j-16*(n+1)=j-16 by omega]
  have q := clock _ _ _ _ g 8 i (by omega)
  rw [show a+↑(16*n:Nat)+↑i+↑(8:Nat)=a+8+↑(16*n+i:Nat) by omega] at q
  exact q.symm.trans (pulseCheck v r ⟨i,l⟩)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Entry
