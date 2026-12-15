import Rule30.WatchMotionCheck

/-!
A different, stationary preparation for the control bit.
The column at site zero reads 010111111111111 in time.
The right-hand word may change at every visit.
-/
namespace Rule30.Watched.Control.Seven.Edge.Harbor

def clock (t : Nat) := (32762:Nat).testBit (t%15)
private def turn (w : Nat) := ((w >>> 1) &&& 16383) ||| ((w &&& 1) <<< 14)
private def inverse (p : Nat × Nat) := (turn p.1 ^^^ (p.1 ||| p.2),p.1)

def column : Nat → Nat × Nat
  | 0 => (32762,0)
  | i+1 => inverse (column i)

def field (t i : Nat) : Pair :=
  ((column i).1.testBit (t%15),(column i).2.testBit (t%15))

def rail (t : Nat) : Rail := fun i => (field t i).1

theorem period (t : Nat) : rail (t+15)=rail t := by
  funext i
  rw [rail,rail,field,field,show (t+15)%15=t%15 by omega]

private theorem bit (w t : Nat) :
    (turn w).testBit (t%15)=w.testBit ((t+1)%15) := by
  rw [turn,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    show 16383=2^14-1 by decide,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases h : t%15<14
  · simp [h,show ¬14≤t%15 by omega,show 1+t%15=(t+1)%15 by omega]
  simp [show t%15=14 by omega,show (t+1)%15=0 by omega]

theorem backward (t i : Nat) :
    field t (i+1)=push (rail (t+1) i) (field t i) := by
  simp only [field,column,inverse,Nat.testBit_xor,Nat.testBit_or,bit,
    rail,push,localRule]

theorem restore (t : Nat) : shove (rail (t+1)) (clock t)=rail t := by
  have m (i : Nat) : pairs (rail (t+1)) (clock t,false) i=field t i := by
    induction i with
    | zero => simp [pairs,field,column,clock]
    | succ i ih => rw [pairs,backward t i,ih]
  funext i
  exact congrArg Prod.fst (m i)

theorem skew (t i : Nat) (h : 5≤i) : field (t+7) (i+143)=field t i := by
  induction h generalizing t with
  | refl =>
    have s : ∀ k : Fin 15, field (k.val+7) (5+143)=field k.val 5 := by decide +kernel
    have v := s ⟨t%15,by omega⟩
    simp only [field,Nat.mod_mod,show (t%15+7)%15=(t+7)%15 by omega] at v
    exact v
  | @step i _ ih =>
    rw [Nat.succ_add,backward,backward t i,ih,rail,show t+7+1=t+1+7 by omega,ih]
    rfl

theorem periodic (t i : Nat) (h : 5≤i) : rail t (i+2145)=rail t i := by
  have m (n : Nat) : field (t+7*n) (i+143*n)=field t i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc,skew _ _ (by omega),ih]
  have v := m 15
  simp only [field,show (t+7*15)%15=t%15 by omega] at v
  exact congrArg Prod.fst v

theorem phase (t : Nat) :
    rail t 2=false ∧ rail t 1=false ∧ rail t 0=true ↔ t%15=13 := by
  have e : ∀ k : Fin 15, rail k 2=false ∧ rail k 1=false ∧ rail k 0=true ↔ k.val=13 := by
    decide +kernel
  simpa only [rail,field,Nat.mod_mod] using e ⟨t%15,by omega⟩

end Rule30.Watched.Control.Seven.Edge.Harbor
