import Rule30.ForwardLoomCycleLive

/-! The western orbit closes in space after 8370 sites.
An intermediate 930-site shift advances time by two. -/
namespace Rule30.ForwardLoom.Cycle.Live

set_option maxRecDepth 8000

private theorem initial (t : Nat) : field (t+16) (20+930)=field t 20 := by
  have a : column (20+930)=(28376,199279) := by decide +kernel
  have b : column 20=(113504,10687) := by decide +kernel
  have c : ∀i : Fin 18,
      ((28376:Nat).testBit ((i.val+16)%18),(199279:Nat).testBit ((i.val+16)%18))=
      ((113504:Nat).testBit i.val,(10687:Nat).testBit i.val) := by decide +kernel
  unfold field
  rw [a,b,show (t+16)%18=(t%18+16)%18 by omega]
  exact c ⟨t%18,by omega⟩

theorem skew (t i : Nat) (l : 20≤i) : field (t+16) (i+930)=field t i := by
  obtain ⟨j,rfl⟩ : ∃j,i=20+j := ⟨i-20,by omega⟩
  clear l
  induction j generalizing t with
  | zero => exact initial t
  | succ j ih =>
    rw [Nat.add_succ 20 j,Nat.succ_add (20+j) 930,backward (t+16) (20+j+930),backward t (20+j),ih,ground,show t+16+1=t+1+16 by omega,ih]
    rfl

theorem sweep (t i n : Nat) (l : 20≤i) : field (t+16*n) (i+930*n)=field t i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc,skew _ _ (by omega),ih]

theorem spatial (t i : Nat) (l : 20≤i) : ground t (i+8370)=ground t i := by
  have g := sweep t i 9 l
  rw [field,field,show (t+16*9)%18=t%18 by omega] at g
  exact congrArg Prod.fst g

theorem around (t i n : Nat) (l : 20≤i) :
    ground t (i+8370*n)=ground t i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ,←Nat.add_assoc,spatial _ _ (by omega),ih]

end Rule30.ForwardLoom.Cycle.Live
