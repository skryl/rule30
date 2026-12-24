import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightCommandProgram

/-!
The entire eastern word after each operation uniquely determines its predecessor and the chosen instruction.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem undoUpdate {u v : Nat} (h : update 1 u=update 1 v) : u=v := by
  by_cases e : u=v
  · exact e
  have a (i : Nat) (l : u+v≤i) : u.testBit i=v.testBit i := by
    have q : i<2^i := Nat.lt_two_pow_self
    rw [Nat.testBit_lt_two_pow (by omega),Nat.testBit_lt_two_pow (by omega)]
  obtain ⟨i,b,g⟩ := last e _ a
  have z := update_bit (L:=1) (i:=i) (j:=0) u
  rw [h,update_bit] at z
  simp only [bit,Nat.one_mul,Nat.add_zero] at z
  rw [localRule,localRule,g (i+1) (by omega),g (i+2) (by omega)] at z
  exact False.elim (b (Bool.xor_left_inj.mp z.symm))

theorem undoEvolve {u v : Nat} (t : Nat) (h : evolve u t=evolve v t) : u=v := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih (undoUpdate h)

theorem identify : ∀m n : Fin 5, ∀b d : Bool,
    token ⟨m,b⟩%512=token ⟨n,d⟩%512 → m=n ∧ b=d := by
  decide +kernel

theorem unpair {c d : Op} {u v : Nat} (h : transfer c u=transfer d v) :
    c=d ∧ u=v := by
  have y := undoEvolve 8 h
  constructor
  · have r : token c%512=token d%512 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [show 512=2^9 from rfl,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
      by_cases l : i<9
      · have g := join_left (L:=1) (j:=0) (x:=token c) (y:=u) (by decide) l
        rw [y,join_left (by decide) l] at g
        simp only [bit,Nat.one_mul,Nat.add_zero] at g
        rw [g]
      rw [decide_eq_false l,Bool.false_and,Bool.false_and]
    have e := identify c.m d.m c.u d.u r
    change Op.mk c.m c.u=Op.mk d.m d.u
    rw [e.1,e.2]
  apply Nat.eq_of_testBit_eq
  intro i
  have g := join_right (L:=1) (j:=0) (x:=token c) (y:=u) (show 9≤i+9 by omega)
  rw [y,join_right (by omega)] at g
  simp only [bit,Nat.one_mul,Nat.add_zero,Nat.add_sub_cancel] at g
  exact g.symm

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command
