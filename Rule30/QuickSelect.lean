import Rule30.QuickStart

/-!
The switch and both data inputs are independent initial cells. The
same right suffix follows every choice. No branch information is
supplied after initialization.
-/
namespace Rule30.Quick.Route

def put (j : Nat) (b : Bool) : Nat := if b then 2^j else 0

def seed (w a b : Bool) : Nat := 0x920f632 ||| put 8 w ||| put 23 a ||| put 25 b

def load (w a b : Bool) (u : Nat) := seed w a b ||| (u <<< 57)

def initial (w a b : Bool) (u : Nat) := Watched.state 0 (load w a b u)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem check : ∀ w a b : Bool,
    (∀ d : Fin 37, Clear (sweep (seed w a b) d.val) d.val) ∧
    Finish (sweep (seed w a b) 37) w a b := by decide +kernel

theorem prepared (w a b : Bool) (u : Nat) : Prepared (load w a b u) w a b :=
  Prepared.transfer (check w a b) (Agree.of_or _ _ _)

private theorem bit (j k : Nat) (b : Bool) :
    (put j b).testBit k=(decide (k=j) && b) := by
  cases b <;> simp [put,Nat.testBit_two_pow,eq_comm]

theorem apart (w a b : Bool) (u : Nat) (i : Int) :
    initial w a b u i =
      if i=9 then w else if i=24 then a else if i=26 then b else
        initial false false false u i := by
  by_cases h : i≤0
  · rw [initial,initial,Watched.left _ _ h,Watched.left _ _ h,
      if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [initial,initial,Watched.right,Watched.right]
  have q : ∀ k, k<57 → (u <<< 57).testBit k=false := by
    intro k hk
    rw [Nat.testBit_shiftLeft,decide_eq_false (by omega : ¬57≤k),Bool.false_and]
  by_cases sw : j=8
  · subst j
    simp [load,seed,Nat.testBit_or,bit,q 8 (by decide),
      show (0x920f632:Nat).testBit 8=false by decide]
  by_cases first : j=23
  · subst j
    simp [load,seed,Nat.testBit_or,bit,q 23 (by decide),
      show (0x920f632:Nat).testBit 23=false by decide]
  by_cases second : j=25
  · subst j
    simp [load,seed,Nat.testBit_or,bit,q 25 (by decide),
      show (0x920f632:Nat).testBit 25=false by decide]
  simp [load,seed,Nat.testBit_or,bit,sw,first,second,show 1+↑j≠(9:Int) by omega,
    show 1+↑j≠(24:Int) by omega,show 1+↑j≠(26:Int) by omega]

private theorem low (w a b : Bool) : (seed w a b).testBit 0=false := by
  cases w <;> cases a <;> cases b <;> decide

private theorem small (w a b : Bool) : seed w a b<2^57 := by
  cases w <;> cases a <;> cases b <;> decide

def header (w a b : Bool) := List.ofFn (fun i : Fin 56 => (seed w a b).testBit (i.val+1))

theorem encoded (w a b : Bool) (data : List Bool) :
    Watched.code.row (header w a b++data)=initial w a b (Watched.pack data) := by
  rw [Watched.encoded,Watched.row,initial]
  apply congrArg (Watched.state 0)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftLeft,load,Nat.testBit_or,Nat.testBit_shiftLeft]
  cases j with
  | zero => rw [low];rfl
  | succ j =>
    rw [decide_eq_true (show j+1≥1 by omega),Bool.true_and,Nat.add_sub_cancel,
      Watched.pack_bit]
    by_cases h : j<56
    · rw [List.getElem?_append_left (by simp [header,h]),
        List.getElem?_eq_getElem (by simp [header,h]),
        decide_eq_false (by omega : ¬j+1≥57),Bool.false_and,Bool.or_false]
      simp only [header,List.getElem_ofFn];rfl
    rw [List.getElem?_append_right (by simp [header];omega),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small _ _ _)
        (Nat.pow_le_pow_right (by decide) (by omega))),Bool.false_or,
      decide_eq_true (show j+1≥57 by omega),Bool.true_and,Watched.pack_bit,
      show j+1-57=j-56 by omega]
    simp [header]

end Rule30.Quick.Route
