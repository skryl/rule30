import Rule30.LampSteerTable

/-! Literal input pins and a separate program field. The initial word
need not end immediately after the programmed portion. -/
namespace Rule30.LampSteer
open Quick.Seven.Library.Steer.Motor
set_option Elab.async false
set_option exponentiation.threshold 8192
set_option maxRecDepth 10000

theorem pin_bit (a : Input) (i j k : Nat) :
    (pin a i j).testBit k = (decide (j=k) && a.val.testBit i) := by
  cases e : a.val.testBit i <;> simp [pin,e,Nat.testBit_two_pow]

theorem field : ∀ g : Op, (program g).testBit 7 = false ∧
    (program g).testBit 9 = false ∧ (program g).testBit 10 = false := by decide +kernel

private theorem head (j : Int) (x y : Nat) (i : Int) (l : i < j+30) :
    seed j x i = seed j y i := by
  by_cases a : i<j
  · rw [(prepared _ _).head.rail _ a,(prepared _ _).head.rail _ a]
  obtain ⟨k,rfl,hk⟩ : ∃ k : Nat, i=j+↑k ∧ k<30 := ⟨(i-j).toNat,by omega,by omega⟩
  rw [←(prepared _ _).head.word _ hk,←(prepared _ _).head.word _ hk]

theorem raw (g : Op) (a : Input) (high : Nat) :
    board g a high 189 = a.val.testBit 0 ∧
    board g a high 191 = a.val.testBit 1 ∧
    board g a high 192 = a.val.testBit 2 := by
  rw [board,show (189:Int)=19+30+↑(140:Nat) by decide,
    show (191:Int)=19+30+↑(142:Nat) by decide,show (192:Int)=19+30+↑(143:Nat) by decide,
    (prepared _ _).data,(prepared _ _).data,(prepared _ _).data]
  obtain ⟨f,u,v⟩ := field g
  simp [initial,data,Nat.testBit_or,Nat.testBit_shiftLeft,pin_bit,f,u,v,
    show frame.testBit 140=false by decide,show frame.testBit 142=false by decide,
    show frame.testBit 143=false by decide]

theorem others (g : Op) (a b : Input) (high : Nat) (i : Int)
    (p : i≠189) (q : i≠191) (r : i≠192) :
    board g a high i = board g b high i := by
  by_cases l : i<19+30
  · exact head _ _ _ _ l
  obtain ⟨k,rfl⟩ : ∃ k : Nat, i=19+30+↑k := ⟨(i-49).toNat,by omega⟩
  rw [board,board,(prepared _ _).data,(prepared _ _).data]
  simp [initial,data,Nat.testBit_or,pin_bit,show 140≠k by omega,show 142≠k by omega,
    show 143≠k by omega]

theorem program_only (g h : Op) (a : Input) (high : Nat) (i : Int)
    (l : i<182 ∨ 201<i) : board g a high i = board h a high i := by
  by_cases low : i<19+30
  · exact head _ _ _ _ low
  obtain ⟨k,rfl⟩ : ∃ k : Nat, i=19+30+↑k := ⟨(i-49).toNat,by omega⟩
  rw [board,board,(prepared _ _).data,(prepared _ _).data]
  have clear (g : Op) : (program g <<< 133).testBit k = false := by
    rw [Nat.testBit_shiftLeft]
    by_cases e : 133≤k
    · rw [program,Nat.testBit_mod_two_pow,decide_eq_false (by omega : ¬k-133<20)]
      simp
    simp [e]
  simp only [initial,data,Nat.testBit_or,clear]

/-- A one-site diagnostic on a copy of a row. -/
def flip (u : Row) (k : Int) : Row := fun i => u i ^^ decide (i=k)

theorem flip_seed (w : Nat) (j : Int) (n : Nat) :
    flip (seed j w) (j+30+↑n) = seed j (w ^^^ 2^n) := by
  funext i
  by_cases l : i<j+30
  · rw [flip,decide_eq_false (by omega : ¬i=j+30+↑n),Bool.xor_false,head j _ _ i l]
  obtain ⟨k,rfl⟩ : ∃ k : Nat, i=j+30+↑k := ⟨(i-j-30).toNat,by omega⟩
  rw [flip,(prepared _ _).data,(prepared _ _).data,Nat.testBit_xor,Nat.testBit_two_pow]
  exact congrArg (fun b => w.testBit k ^^ b) (decide_eq_decide.mpr (by omega))

end Rule30.LampSteer
