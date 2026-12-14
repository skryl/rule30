import Rule30.QuickDispatchRun
import Rule30.QuickDispatchData

/-!
The two input bits occupy sites 2 and 5. Sites 6 through 20
are reserved for the program. Any finite extra payload may start
at site 126. Its contents do not affect the first dispatch.
-/
namespace Rule30.Quick.Dispatch
open Return (half resume start Safe)
open Pace (firstBit secondBit)

def load (g h : Fin 16) (a b : Bool) (u : Nat) := seed g h a b ||| (u <<< 125)
def initial (g h : Fin 16) (a b : Bool) (u : Nat) := start (load g h a b u)

variable {x y : Nat}

private theorem first (e : Agree x y 9) :
    tagged x=tagged y ∧ firstBit x=firstBit y ∧ secondBit x=secondBit y := by
  have f : Agree (sweep x 1) (sweep y 1) 8 := e.sweep
  unfold tagged firstBit secondBit enable
  simp only [e 0 (by decide),f 2 (by decide),f 3 (by decide),f 4 (by decide),f 5 (by decide),
    f 6 (by decide),f 7 (by decide),and_self]

private theorem equal (p q : Bool) (k : Nat) (e : Agree x y (1+8*k)) :
    verify p q x k=verify p q y k := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,b,c⟩ := first (e.smaller (by omega))
    have m : Agree (Quick.next x) (Quick.next y) (1+8*k) :=
      Agree.sweep (n:=1+8*k) (t:=8) (e.smaller (by omega))
    rw [verify,verify,a,b,c,Return.leap_eq,Return.leap_eq,ih m]

theorem valid {a p q : Bool} (e : Agree x y 125) (v : Good y a p q) : Good x a p q := by
  have s : ∀ d, d≤4 → Agree (half x d) (half y d) (125-d) := by
    intro d
    induction d with
    | zero => exact fun _ => e
    | succ d ih =>
      intro l
      rw [half,half]
      apply Agree.tick
      rw [show 125-(d+1)+1=125-d by omega]
      exact ih (by omega)
  have w : Agree (resume x) (resume y) 121 := s 4 (by decide)
  refine ⟨⟨(s 3 (by decide) 0 (by decide)).trans v.1.1,w.ready (by decide) v.1.2⟩,
    (w 0 (by decide)).trans v.2.1,(equal p q 15 w).trans v.2.2⟩

theorem computer (g h : Fin 16) (a b : Bool) (u : Nat) :
    let z := initial g h a b u
    Pace.Starts z a ∧
    (∃ t, 5≤t ∧ t≤117 ∧ Choice z (Program.value g a b) (Program.value h a b) t) ∧
    ∀ n, ∃ i, n≤i ∧ i<n+9 ∧ ∃ p q,
      (Issue.pattern p q).fires (run z (4+(8*i+1))) ∧
      Pace.Computes (run z (4+(8*i+1))) := by
  obtain ⟨r,e,f⟩ := valid (Agree.of_or _ u 125) (checked h g a b)
  refine ⟨Pace.fromCapture r e,select r f,?_⟩
  intro n
  obtain ⟨i,l,m,p,q,both⟩ := Issue.recurring r.2 n
  refine ⟨i,l,m,p,q,?_⟩
  rw [run_add,initial,load,r.entry.1]
  exact both

theorem size (g h : Fin 16) : program g h<2^15 := Nat.mod_lt _ (by decide)

private theorem fixed (a b : Bool) : (0xd ||| (a.toNat <<< 1) ||| (b.toNat <<< 4))<2^5 := by
  cases a <;> cases b <;> decide

private theorem header (g h : Fin 16) (a b : Bool) (i : Nat) :
    (seed g h a b).testBit i =
    if i=1 then a else if i=4 then b else if i<5 then (0xd:Nat).testBit i
    else (program g h).testBit (i-5) := by
  rw [seed,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases l : i<5
  · rw [decide_eq_false (by omega : ¬5≤i),Bool.false_and,Bool.or_false,if_pos l]
    have p : ∀ v w : Bool, ∀ j : Fin 5,
        (0xd ||| (v.toNat <<< 1) ||| (w.toNat <<< 4)).testBit j.val =
        if j.val=1 then v else if j.val=4 then w else (0xd:Nat).testBit j.val := by
      decide +kernel
    exact p a b ⟨i,l⟩
  have u := Nat.lt_of_lt_of_le (fixed a b) (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 5≤i))
  rw [Nat.testBit_lt_two_pow u,decide_eq_true (by omega : 5≤i),if_neg l,
    if_neg (by omega : i≠1),if_neg (by omega : i≠4),Bool.true_and,Bool.false_or]

theorem layout (g h : Fin 16) (a b : Bool) (u i : Nat) :
    initial g h a b u (1+↑i) =
    if i=1 then a else if i=4 then b else if i<5 then (0xd:Nat).testBit i
    else if i<20 then (program g h).testBit (i-5)
    else if i<125 then false else u.testBit (i-125) := by
  rw [initial,start,right,load,Nat.testBit_or,Nat.testBit_shiftLeft,header]
  by_cases l : i<20
  · rw [if_pos l,decide_eq_false (by omega : ¬125≤i),Bool.false_and,Bool.or_false]
  rw [if_neg l,if_neg (by omega : i≠1),if_neg (by omega : i≠4),if_neg (by omega : ¬i<5),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (size g h)
      (Nat.pow_le_pow_right (by decide) (by omega : 15≤i-5))),Bool.false_or]
  rw [if_neg (by omega : i≠1),if_neg (by omega : i≠4),if_neg (by omega : ¬i<5)]
  split
  · rw [decide_eq_false (by omega : ¬125≤i),Bool.false_and]
  rw [decide_eq_true (by omega : 125≤i),Bool.true_and]

theorem fixedLeft (g h : Fin 16) (a b : Bool) (u : Nat) (i : Int) (l : i≤0) :
    initial g h a b u i=wall 4 (-i).toNat := left _ _ l

end Rule30.Quick.Dispatch
