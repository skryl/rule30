import Rule30.HiddenTileBirchClock

/-! The two extra western clock sites pick out the desired alarms.
On the last sample of the old train the reset has already changed
site negative two. -/
namespace Rule30.HiddenTile.Birch

variable {x y : Row}

theorem narrow (h : detector.fires x) : Mast.detector.fires x := by
  rw [Mast.mark]
  intro i hi
  rw [show (5:Int)+↑i= -2+↑(7+i:Nat) by omega,fires.mp h _ (by omega)]
  exact (show ∀ i : Fin 19,tag.testBit (7+i.val)=(0x546c4 : Nat).testBit i.val
    by decide +kernel) ⟨i,hi⟩

theorem congruent (h : ∀ i,-2≤i → i≤23 → x i=y i) :
    detector.fires x ↔ detector.fires y := by
  rw [fires,fires]
  constructor
  · intro a i l
    rw [←h _ (by omega) (by omega),a _ l]
  intro a i l
  rw [h _ (by omega) (by omega),a _ l]

theorem hot (h : Mast.State true x 9) : detector.fires x := by
  rw [fires]
  intro i hi
  by_cases g : i<2
  · rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · exact (h.1 1).trans (by decide)
    exact (h.1 0).trans (by decide)
  have e := h.2
  simp only [Mast.member,Bool.and_eq_true,beq_iff_eq] at e
  have v := congrArg (fun z : Nat => z.testBit (i-2)) e.1
  dsimp only at v
  rw [Nat.testBit_mod_two_pow,decide_eq_true (by change i-2<26;omega),Bool.true_and,
    Center.word_bit _ _ (by change i-2<32;omega),Int.zero_add] at v
  rw [show (-2:Int)+↑i=↑(i-2:Nat) by omega,v]
  exact (show ∀ i : Fin 26,2≤i.val → (Mast.fixed true 9).testBit (i.val-2)=tag.testBit i.val
    by decide +kernel) ⟨i,hi⟩ (by dsimp;omega)

set_option exponentiation.threshold 5000 in
theorem clock (t : Nat) (l : t<4102) :
    Reed.clock t=Mast.clock (t%14) := by
  rw [Reed.clock,Reed.index,if_pos (by omega)]
  change Reed.full.testBit t=_
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases g : t<14
    · rw [Nat.mod_eq_of_lt g]
      exact (show ∀ i : Fin 14,Reed.full.testBit i.val=Mast.clock i.val
        by decide +kernel) ⟨t,g⟩
    have s : (Reed.full>>>14)%2^4088=Reed.full%2^4088 := by decide +kernel
    have v := congrArg (fun z : Nat => z.testBit (t-14)) s
    simp only [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,decide_eq_true
      (by omega : t-14<4088),Bool.true_and] at v
    rw [show 14+(t-14)=t by omega] at v
    rw [v,ih _ (by omega) (by omega),show (t-14)%14=t%14 by omega]

theorem profile (n t : Nat) (l : t+n<4102) :
    Reed.west t n=Mast.west (t%14) n ∧
    (Reed.column n).2.testBit (Reed.index t)=(Mast.column n).2.testBit (t%14) := by
  induction n generalizing t with
  | zero =>
    refine ⟨clock t l,?_⟩
    change ((0x1f800000000000000000000003fc00:Nat) <<< 4102).testBit (Reed.index t)=
      (0:Nat).testBit (t%14)
    rw [Reed.index,if_pos (by omega),Nat.testBit_shiftLeft,decide_eq_false (by omega)]
    simp
  | succ n ih =>
    refine ⟨?_,(ih t (by omega)).1⟩
    rw [Reed.back,Mast.back _ _ (by omega),(ih t (by omega)).1,
      (ih t (by omega)).2,(ih (t+1) (by omega)).1,show (t%14+1)%14=(t+1)%14 by omega]

theorem before (a b : Bool) (i : Int) (l : -4102≤i) :
    Reed.start a b i=Reed.plain a b i := by
  rw [Reed.start,Reed.plain,Reed.row,Mast.row]
  split
  · exact (profile _ 0 (by omega)).1
  rfl

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
theorem stored (b : Bool) :
    Mast.State true (run (Reed.plain true b) 266) 0 := by
  have g : ∀ b : Bool,
      let v := Reed.drive 0 (Reed.seed true b) 266
      v≠0 ∧ Mast.member true 0 ((v-1)%2^32)=true := by decide +kernel
  have h := Reed.driven (Mast.installed _) (g b).1
  refine ⟨h.1,?_⟩
  rw [Reed.plain,(h.2 _).value]
  exact (g b).2

end Rule30.HiddenTile.Birch
