import Rule30.HiddenTileCurtainDecoy

/-! Recover the verified suffix inside any genuine entry. -/
namespace Rule30.HiddenTile.Curtain.Decoy
open Restart (gap edge tone)
open Ruler (frame)
set_option exponentiation.threshold 1024

theorem window {x : Row} {j i : Int} {k p : Nat}
    (w : Strip x j k p) (lo : j≤i) (hi : i+171≤j+↑k) (h : Strip x i 171 mark) :
    (p >>> (i-j).toNat)%2^171=mark := by
  have sz : mark%2^171=mark := by decide
  conv => rhs;rw [←sz]
  apply Nat.eq_of_testBit_eq
  intro u
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases l : u<171
  · rw [Nat.testBit_shiftRight,←w _ (by omega),←h _ l,
      show j+↑((i-j).toNat+u)=i+↑u by omega]
  simp [l]

theorem recover {x : Row} {n p : Nat} (h : Track x 7475)
    (endAt : Strip (run x 33733) 6730 734 goal)
    (l : n≤7469) (ok : check n p=true) :
    Strip (frame x (33733-n)) (-27003) 734 p ∧
    (∀ s, 33733-n≤s → s≤33733-6900 → ¬detector.fires (run x s)) ∧
    (6777≤n → Balance.detector.fires (run x (33733-6777))) := by
  induction n generalizing p with
  | zero =>
    rw [Nat.sub_zero]
    rw [check,decide_eq_true_eq] at ok
    refine ⟨?_,by intro _ _ _;omega,by intro;omega⟩
    intro i hi
    rw [frame,show (-27003:Int)+↑i+↑(33733:Nat)=6730+↑i by omega,
      endAt _ hi,←ok,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  | succ n ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨a,b,c,d⟩,e⟩ := ok
    obtain ⟨f,g,u⟩ := ih (by omega) e
    rw [show 33733-n=33733-(n+1)+1 by omega] at f
    have w : Strip (frame x (33733-(n+1))) (-27003+↑(734:Nat)) 9
        ((extend (n+1) p >>> 734)%512) := by
      rw [b]
      exact h _ (by change _≤33733;omega)
    have r := Restart.backwards w f
    refine ⟨?_,?_,?_⟩
    · intro i hi
      have z := congrArg (fun v : Nat => v.testBit i) a
      dsimp only at z
      rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true hi,
        Bool.true_and,Bool.true_and] at z
      exact (r _ (by omega)).trans z
    · intro s lo hi
      by_cases t : 33733-n≤s
      · exact g _ t hi
      rw [show s=33733-(n+1) by omega,fires]
      intro bad
      have z := window r (by omega) (by omega) bad
      rw [show (-170-↑(33733-(n+1))- -27003:Int).toNat=n+1-6900 by omega] at z
      exact c (by omega) z
    · intro l
      by_cases t : 6777≤n
      · exact u t
      have s : n+1=6777 := by omega
      rw [Balance.fires,←s]
      intro i hi
      rw [show (-12:Int)-↑(33733-(n+1))+↑i= -27003+↑(35+i) by omega,
        r _ (by omega)]
      have z := congrArg (fun v : Nat => v.testBit i) (d s)
      dsimp only at z
      rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true hi,Bool.true_and] at z
      exact z

end Rule30.HiddenTile.Curtain.Decoy
