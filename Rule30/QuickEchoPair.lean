import Rule30.QuickEchoData
import Rule30.QuickEchoReplay

/-!
Each unedited orbit calculates G(a,b), then H(a,G(a,b)) or
H(b,G(a,b)). A diagnostic run supplies v at just the first latch
and proves the next reported result is H(a,v) or H(b,v). Either
value reaches both operands of the next NAND.
-/
namespace Rule30.Quick.Dispatch.Feed
open Return (Safe resume start)

variable {x : Nat} {p q v : Bool}

theorem pair (a : Good x p q v) : Pair (start x) p q v := by
  obtain ⟨r,h⟩ := a
  obtain ⟨i,_,e,u,k⟩ := sound h
  obtain ⟨j,m⟩ := (Bool.and_eq_true _ _).mp u
  have w := receipt r e k
  rw [beq_iff_eq.mp j] at w
  obtain ⟨f,s⟩ := replace_ok r e v
  obtain ⟨l,_,g,z,n⟩ := sound m
  obtain ⟨b,d⟩ := (Bool.and_eq_true _ _).mp z
  have y := receipt s g n
  rw [beq_iff_eq.mp b] at y
  have bound := of_decide_eq_true d
  exact ⟨5+8*i,5+8*l,by omega,by omega,by omega,w,by rw [f];exact y⟩

def loaded (s : Bool) (g h : Fin 16) (a b : Bool) (suffix : Nat) :=
  seed s g h a b ||| (suffix <<< 445)

def initial (s : Bool) (g h : Fin 16) (a b : Bool) (suffix : Nat) :=
  start (loaded s g h a b suffix)

private theorem safe {y : Nat} (r : Safe y) (e : Agree x y 445) : Safe x := by
  have u : ∀ k, k≤4 → Agree (Return.half x k) (Return.half y k) (445-k) := by
    intro k
    induction k with
    | zero => exact fun _ => e
    | succ k ih =>
      intro z
      rw [Return.half,Return.half]
      apply Agree.tick
      rw [show 445-(k+1)+1=445-k by omega]
      exact ih (by omega)
  exact ⟨(u 3 (by decide) 0 (by decide)).trans r.1,(u 4 (by decide)).ready (by decide) r.2⟩

theorem diagnostic (s : Bool) (g h : Fin 16) (a b v : Bool) (suffix : Nat) :
    Pair (initial s g h a b suffix) (Program.value g a b)
      (Program.value h (keep s a b) v) v := by
  have z := checked s h g a b v
  let x := seed s g h a b
  have e := Agree.of_or x suffix 445
  apply (pair z).transfer (safe z.1 e)
  intro i hi
  by_cases l : i≤0
  · rw [start,start,left _ _ l,left _ _ l]
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [start,start,right,right]
  exact e j (by omega)

theorem computer (s : Bool) (g h : Fin 16) (a b : Bool) (suffix : Nat) :
    Consecutive (initial s g h a b suffix) (Program.value g a b)
      (Program.value h (keep s a b) (Program.value g a b)) :=
  (diagnostic s g h a b (Program.value g a b) suffix).ordinary

theorem size (s : Bool) (g h : Fin 16) : program s g h<2^25 := Nat.mod_lt _ (by decide)

private theorem bit (j k : Nat) (b : Bool) :
    (b.toNat <<< j).testBit k=(decide (k=j) && b) := by
  cases b
  · simp
  rw [Bool.toNat_true,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
  simp [eq_comm]

theorem layout (s : Bool) (g h : Fin 16) (a b : Bool) (suffix i : Nat) :
    initial s g h a b suffix (1+↑i) =
    if i=6 then a else if i=13 then b else if i<25 then (program s g h).testBit i
    else if i<445 then false else suffix.testBit (i-445) := by
  rw [initial,start,right,loaded,seed,Nat.testBit_or,Nat.testBit_or,Nat.testBit_or,
    bit,bit,Nat.testBit_shiftLeft]
  by_cases low : i<25
  · rw [decide_eq_false (by omega : ¬445≤i),Bool.false_and,Bool.or_false,if_pos low]
    by_cases u : i=6
    · subst i;simp [(clear s g h).1]
    by_cases w : i=13
    · subst i;simp [(clear s g h).2]
    simp [u,w]
  have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (size s g h)
    (Nat.pow_le_pow_right (by decide) (by omega : 25≤i)))
  by_cases k : i<445
  · simp [low,k,off,show i≠6 by omega,show i≠13 by omega,show ¬445≤i by omega]
  simp [low,k,off,show i≠6 by omega,show i≠13 by omega,show 445≤i by omega]

theorem left_panel (s : Bool) (g h : Fin 16) (a b : Bool) (suffix : Nat) (i : Int) (l : i≤0) :
    initial s g h a b suffix i=wall 4 (-i).toNat := left _ _ l

end Rule30.Quick.Dispatch.Feed
