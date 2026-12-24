import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightSelect

/-!
The physical nine-column evolution depends only on the first sixteen eastern cells.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

variable {x : Row} {o : Int}

theorem restrictWord (x : Row) (o : Int) {m n : Nat} (l : m≤n) :
    word x o n % (2^m)=word x o m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,word,word,pack_bit,pack_bit]
  by_cases h : i<m
  · rw [decide_eq_true h,decide_eq_true (show i<n by omega)];rfl
  rw [decide_eq_false h,Bool.false_and,Bool.false_and]

theorem joinedWide (h : Wall x o) (i : Nat) (l : i<32) :
    (joinWord (word x o 16)).testBit i=x (o-16+↑i) := by
  by_cases v : i<16
  · have a := join_left (j:=0) (L:=1) (x:=13318) (y:=word x o 16) (by decide) v
    simp only [bit,Nat.one_mul,Nat.add_zero] at a
    rw [joinWord,a,show o-16+↑i=o-1-↑(15-i : Nat) by omega,h]
    exact front ⟨i,v⟩
  have a := join_right (j:=0) (L:=1) (x:=13318) (y:=word x o 16) (show 16≤i by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at a
  rw [joinWord,a,takeWord _ _ _ _ (by omega),show o+↑(i-16 : Nat)=o-16+↑i by omega]

theorem nextNine (h : Wall x o) :
    advance (word x o 16)%512=word (Rule30.run x 8) (o-1) 9 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show 512=2^9 from rfl,Nat.testBit_mod_two_pow]
  conv => rhs; rw [word,pack_bit]
  by_cases a : i<9
  · rw [decide_eq_true a,Bool.true_and,Bool.true_and,advance,Nat.testBit_shiftRight,
      clock _ _ _ _ (joinedWide h) 8 (7+i) (by omega),show o-16+↑(7+i : Nat)+↑(8 : Nat)=o-1+↑i by omega]
  rw [decide_eq_false a,Bool.false_and,Bool.false_and]

theorem paired {u v : Nat} (h : u%64=v%64) :
    gate u=gate v ∧ gate (u ^^^ 1)=gate (v ^^^ 1) := by
  constructor
  · rw [gate,gate,h]
  have q : (u ^^^ 1)%64=(v ^^^ 1)%64 := by
    rw [show 64=2^6 from rfl] at h ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have e := congrArg (fun w : Nat => w.testBit i) h
    change (u%2^6).testBit i=(v%2^6).testBit i at e
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow] at e ⊢
    rw [Nat.testBit_xor,Nat.testBit_xor]
    by_cases a : i<6
    · rw [decide_eq_true a,Bool.true_and,Bool.true_and] at e ⊢
      rw [e]
    rw [decide_eq_false a,Bool.false_and,Bool.false_and]
  rw [gate,gate,q]

theorem projections {u v : Nat} (h : u%512=v%512) :
    useRank u=useRank v ∧ setRank u=setRank v := by
  constructor
  · rw [useRank,useRank,show u%64=v%64 by omega]
  rw [setRank,setRank,h]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight
