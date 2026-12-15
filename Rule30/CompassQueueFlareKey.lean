import Rule30.CompassQueueFlareKeyTable

/-! The finite backward table applies to an ordinary row with no
restrictions on the two high bits needed for inversion. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
open Center (word_bit)
open Center.Reverse (word short invert invert_ok)
open Rim (model Boundary)

variable {x : Row} {a : Int} {j : Index}

theorem boundary (h : Profile x a j) : Boundary x a := by
  refine ⟨phase j,h.1,?_⟩
  have g := (departure j).1
  rw [←h.2,word_bit _ _ (by decide),Int.natCast_zero,Int.add_zero] at g
  exact g

theorem extend (h : Profile x a j) (i : Int) (g : i<a+17) :
    x i=model (phase j) (label j) (i-a) := by
  rw [model]
  split
  · exact h.1 i (by omega)
  rw [←h.2,word_bit _ _ (by omega),show a+↑(i-a).toNat=i by omega]

set_option maxHeartbeats 900000 in
theorem previous (h : Profile (Rule30.step x) a j) :
    ∃ k, 2≤k.val ∧ Profile x (a-↑(distance j)) k ∧
      phase k%143=(phase j-39-↑(distance j))%143 := by
  let e : Fin 4 := ⟨word x (a-32+↑(48:Nat)) 2,short ..⟩
  let k := prior j e
  let d := distance j
  obtain ⟨lo,hi⟩ := (departure j).2.2
  change 0<d at lo
  change d≤32 at hi
  obtain ⟨u,f,s,g⟩ := checked j e
  refine ⟨k,u,?_,f⟩
  have b := Back.prior h.1
  have w : word (Rule30.step x) (a-32+1) 48=word (model (phase j) (label j)) (-31) 48 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases r : i<48
    · rw [word_bit _ _ r,word_bit _ _ r,extend h _ (by omega)]
      rw [show a-32+1+↑i-a= -31+↑i by omega]
    have m := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt r)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) m),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) m)]
  change invert _ (word x (a-32+↑(48:Nat)) 2) 48%2^(32-d+17)=
    word (model (phase k) (label k)) (↑d-32) (32-d+17) at g
  rw [←w,invert_ok] at g
  have t (i : Int) (l : a-32≤i) (v : i<a-↑d+17) :
      x i=model (phase k) (label k) (i-(a-↑d)) := by
    let r := (i-(a-32)).toNat
    have m : r<32-d+17 := by unfold r;omega
    have z := congrArg (fun y : Nat => y.testBit r) g
    dsimp only at z
    rw [Nat.testBit_mod_two_pow,decide_eq_true m,Bool.true_and,
      word_bit _ _ (by omega),word_bit _ _ m,
      show a-32+↑r=i by unfold r;omega,
      show ↑d-32+↑r=i-(a-↑d) by unfold r;omega] at z
    exact z
  change phase k%143=(phase j-39-↑d)%143 at f
  change Profile x (a-↑d) k
  constructor
  · intro i gi
    by_cases z : i<a-32
    · rw [b _ z]
      exact same (by omega)
    rw [t _ (by omega) (by omega),model,if_pos (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l : i<17
  · rw [word_bit _ _ l,t _ (by omega) (by omega),model,if_neg (by omega),
      show (a-↑d+↑i-(a-↑d)).toNat=i by omega]
  have m := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt l)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..) m),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le s m)]

theorem closer (j : Index) : 0<distance j := (departure j).2.2.1

theorem excluded (j : Index) (h : 2≤j.val) : label j≠721 ∧ label j≠9937 :=
  (departure j).2.1 h

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Key
