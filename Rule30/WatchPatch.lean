import Rule30.WatchRouter

/-!
A short right-hand template enters exactly the same four recurrent
states by ordinary passes alone. Only sites 14 and 16 depend on the
operands. Every higher bit beyond the specified low prefix is free.
-/
namespace Rule30.Watched.Control.Store.Banks.Patch

def bits (a b : Bool) := 0x10609 ||| (a.toNat <<< 12) ||| (b.toNat <<< 14)

def Has (w : Nat) (a b : Bool) := w%2^60=bits a b

def store (a b : Bool) (z : Nat) := bits a b+2^60*z

theorem encode (a b : Bool) (z : Nat) : Has (store a b z) a b := by
  have t : ∀ u v : Bool, bits u v<2^60 := by decide +kernel
  unfold Has store
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (t a b)]

variable {w : Nat} {a b : Bool}

theorem ports (h : Has w a b) :
    w.testBit 12=a ∧ w.testBit 14=b ∧ w.testBit 1=false ∧
    w.testBit 5=false ∧ w.testBit 6=false := by
  have z := Match.same (n:=60) h
  rw [z 12 (by decide),z 14 (by decide),z 1 (by decide),z 5 (by decide),z 6 (by decide)]
  cases a <;> cases b <;> decide +kernel

theorem fixed_sites (a b c d : Bool) (z i : Nat) (p : i≠12) (q : i≠14) :
    (store a b z).testBit i=(store c d z).testBit i := by
  have data (m : Nat) (u : Bool) (j : Nat) (e : j≠m) :
      (u.toNat <<< m).testBit j=false := by
    rw [Nat.testBit_shiftLeft]
    by_cases le : m≤j
    · have pos : 0<j-m := by omega
      have k := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤j-m by omega)
      have f : u.toNat<2^(j-m) := by cases u <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega
      rw [Nat.testBit_lt_two_pow f,Bool.and_false]
    simp [Nat.not_le.mpr (by omega : j<m)]
  by_cases lt : i<60
  · rw [Match.same (n:=60) (encode a b z) i lt,Match.same (n:=60) (encode c d z) i lt]
    simp only [bits,Nat.testBit_or,data 12 _ i p,data 14 _ i q]
  have high (u v : Bool) : store u v z >>> 60=z := by
    have r : bits u v<2^60 := by cases u <;> cases v <;> decide +kernel
    rw [Nat.shiftRight_eq_div_pow,store,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt r,Nat.zero_add]
  rw [show i=60+(i-60) by omega,←Nat.testBit_shiftRight,←Nat.testBit_shiftRight,
    high,high]

private theorem table : ∀ u v : Bool,
    let x := bits u v
    let y := word x 10 <<< 1
    quietFor x 10=true ∧ y%2^(width (!u))∈roots (!u) ∧ payload (!u) y=(u ^^ v) :=
  by decide +kernel

theorem acquired (h : Has w a b) :
    live w 10 ∧ Tagged (word w 10 <<< 1) (!a) (a ^^ b) := by
  obtain ⟨i,j,k⟩ := table a b
  have u := Match.same (n:=60) h
  have y := Match.later (n:=20) 10 u
  have z : Match (word w 10 <<< 1) (word (bits a b) 10 <<< 1) 20 := by
    intro t ht
    rw [Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,y _ (by omega)]
  exact ⟨u.symm.live 10 (by decide) ((checks _ _).mp i),
    Tagged.of_match ⟨j,k⟩ z (lower _).2⟩

theorem tick_pair {x : Nat} {m q : Bool} (h : Tagged (x <<< 1) m q) :
    mark x=false ∧ Tagged (next x <<< 1) m (!q) := by
  have p : (pass x).testBit 0=false := h.step.signals.1
  refine ⟨(contact x).symm.trans p,?_⟩
  rw [next,low p]
  exact h.step

theorem sustain (h : Has w a b) (n : Nat) :
    live w (10+2*n) ∧ Tagged (word w (10+2*n) <<< 1) (!a) (a ^^ b) := by
  induction n with
  | zero => exact acquired h
  | succ n ih =>
    obtain ⟨p,t⟩ := ih
    obtain ⟨a1,a2⟩ := tick_pair t
    obtain ⟨b1,b2⟩ := tick_pair a2
    rw [show 10+2*(n+1)=10+2*n+1+1 by omega,succ,succ]
    refine ⟨?_,by simpa using b2⟩
    intro i hi
    by_cases l : i<10+2*n
    · exact p i l
    rcases (show i=10+2*n ∨ i=10+2*n+1 by omega) with rfl|rfl
    · exact a1
    rw [succ]
    exact b1

end Rule30.Watched.Control.Store.Banks.Patch
