import Rule30.MotorLoopWrite

/-! Distinguish uninterrupted computation from two controlled diagnostics.
The former computes a reset decision for all four independent inputs.
In the latter, changing exactly one cell at either checkpoint can reverse
the decision, with every other site fixed at the moment of the edit. -/
namespace Rule30.Quick.Seven.Library.Steer.Motor.Loop

def flipAt (e : Bool) (k : Int) (x : Row) : Row :=
  fun i => x i ^^ (e && decide (i=k))

theorem unchanged (k : Int) (x : Row) : flipAt false k x=x := by
  funext i; simp [flipAt]

theorem flipped (j : Int) (w n : Nat) (e : Bool) :
    flipAt e (j+30+↑n) (seed j w)=seed j (change e n w) := by
  cases e
  · exact unchanged _ _
  funext i
  simp only [flipAt,Bool.true_and,change,↓reduceIte]
  by_cases left : i<j+30
  · rw [decide_eq_false (by omega : ¬i=j+30+↑n),Bool.xor_false]
    by_cases l : i<j
    · rw [(prepared _ _).head.rail i l,(prepared _ _).head.rail i l]
    obtain ⟨r,rfl,hr⟩ : ∃ r : Nat, i=j+↑r ∧ r<30 :=
      ⟨(i-j).toNat,by omega,by omega⟩
    rw [←(prepared _ _).head.word _ hr,←(prepared _ _).head.word _ hr]
  obtain ⟨r,rfl⟩ : ∃ r : Nat, i=j+30+↑r := ⟨(i-j-30).toNat,by omega⟩
  rw [(prepared _ _).data,(prepared _ _).data,Nat.testBit_xor,Nat.testBit_two_pow]
  congr 1
  exact decide_eq_decide.mpr (by omega)

theorem changed_start (j : Int) (x : Nat) (d : Bool) :
    flipAt d (j+92) (start j x)=start j (change d 0 x) := by
  rw [start,start,show j+92=j+30+↑(62:Nat) by omega,flipped]
  apply congrArg (seed j)
  cases d
  · rfl
  simp only [change,↓reduceIte]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i<62
  · have e : load x%2^62=load (x ^^^ 2^0)%2^62 := by unfold load;omega
    rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false (show ¬62=i by omega),
        Bool.xor_false,mod_bits e hi]
  obtain ⟨r,rfl⟩ : ∃ r, i=62+r := ⟨i-62,by omega⟩
  rw [Nat.testBit_xor,Nat.testBit_two_pow,load_high,load_high,Nat.testBit_xor,Nat.testBit_two_pow]
  congr 1
  exact decide_eq_decide.mpr (by omega)

def checkpoint (a b : Bool) (u : Nat) (edit : Bool) :=
  run (flipAt edit 109 (run (start 19 (args a b u)) 11)) 11

theorem ordinary (a b : Bool) (u : Nat) :
    checkpoint a b u false=run (start 19 (args a b u)) 22 := by
  rw [checkpoint,unchanged,←run_add]

theorem checkpoint_row (a b : Bool) (u : Nat) (e : Bool) :
    checkpoint a b u e=seed 21 (finalWord a b u e) := by
  rw [checkpoint,phase,show (109:Int)=19+1+30+↑(59:Nat) by decide,flipped]
  have ok : trigger (interim a b u e)=false := by
    have h := preserved (args a b u)
    have l : interim a b u e%2^54=fixed := by
      cases e
      · exact h
      simp only [interim,change,↓reduceIte,Nat.xor_mod_two_pow,h]
      decide
    unfold trigger
    unfold fixed at l
    exact decide_eq_false (by omega)
  exact ((prepared (19+1) _).next ok).whole

theorem single_cell_write (a b : Bool) (u : Nat) (e : Bool) :
    checkpoint a b u e 113=(a && (nand a b ^^ e)) := by
  rw [checkpoint_row,show (113:Int)=21+30+↑(62:Nat) by decide,(prepared _ _).data,
    ←value a b u e,written,←Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]

theorem rearmed (a b : Bool) (u : Nat) :
    checkpoint a b u false=start 21 (written a b u false) := by
  rw [ordinary,cycle _ (enabled_args _ _ _)]
  rfl

theorem rearmed_edit (u : Nat) :
    checkpoint true false u true=start 21 (written true false u true) := by
  rw [checkpoint_row,special];rfl

def Resets (x : Row) : Prop := ∃ y, run x 22=start 23 y

theorem second_attempt (a b : Bool) (u : Nat) (d : Bool) :
    Resets (flipAt d 113 (checkpoint a b u false)) ↔ (insert a b ^^ d)=false := by
  rw [rearmed,show (113:Int)=21+92 by decide,changed_start]
  change (∃ y, run _ 22=start (21+2) y) ↔ _
  rw [cycle_iff,branch,Bool.not_eq_true']

theorem edited_attempt (u : Nat) (d : Bool) :
    Resets (flipAt d 113 (checkpoint true false u true)) ↔ d=false := by
  rw [rearmed_edit,show (113:Int)=21+92 by decide,changed_start]
  change (∃ y, run _ 22=start (21+2) y) ↔ _
  rw [cycle_iff,edited_branch,Bool.not_eq_true']

/-- No edits at any tick. NAND feeds a write, then the written bit
determines whether the frame is restored a second time. -/
theorem autonomous (a b : Bool) (u : Nat) :
    let x := start 19 (args a b u)
    run x 11 109=nand a b ∧ run x 22 113=insert a b ∧
    run x 22=start 21 (payload (args a b u)) ∧
    ((∃ y, run x 44=start 23 y) ↔ run x 22 113=false) := by
  have val := single_cell_write a b u false
  rw [ordinary,Bool.xor_false] at val
  refine ⟨(logic_cells a b u).2.2.2,val,cycle _ (enabled_args _ _ _),?_⟩
  have res := second_attempt a b u false
  rw [unchanged,ordinary,Bool.xor_false,Resets] at res
  rw [val,show (44:Nat)=22+22 by decide,run_add]
  exact res

end Rule30.Quick.Seven.Library.Steer.Motor.Loop
