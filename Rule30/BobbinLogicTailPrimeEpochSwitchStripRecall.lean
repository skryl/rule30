import Rule30.BobbinLogicTailPrimeEpochSwitchStripDispatch

/-! The same two data bits have another use. After the first branch,
the head reaches a 00 instruction carrying the original pin and its
position records the NAND. Only a finite prefix of the body is needed. -/
namespace Rule30.WriteChain.Strip.Launch.Pins

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def moment (b q : Bool) : Nat := if q then if b then 17 else 16 else 20

def amount (b q : Bool) : Nat := 2+(!(q && b)).toNat

def mark (b q : Bool) := pad (amount b q) [false,false,false,b]

def memoryAt (k : Nat) (b q : Bool) := (body b (state b q []) (count k)).take 24

private theorem base24 (b q : Bool) (v : Word) :
    (state b q v).take 24=(state b q []).take 24 := by
  have g {n : Nat} {v w : Word} {u : Bool} (h : v.take (n+1)=w.take (n+1)) :
      (raw u v).take n=(raw u w).take n := by
    rw [←raw_take,h,raw_take]
  rw [state,state,receiver,receiver,List.take_drop,List.take_drop]
  apply congrArg (List.drop 10)
  unfold east4 east3 east2 east1
  apply g
  apply g
  apply g
  apply g
  rfl

private theorem wraps : ∀b q : Bool, memoryAt 3 b q=memoryAt 2 b q := by decide +kernel

private theorem stamps : ∀j : Fin 3,∀b q : Bool,
    (forward (stock 0 b (memoryAt j.val b q)) (moment b q)).take (mark b q).length=
      mark b q := by decide +kernel

theorem plateau (k : Nat) (b q : Bool) :
    memoryAt (k+2) b q=memoryAt 2 b q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [memoryAt,memoryAt] at ih
    have z := body_take b 6 ih
    rw [←body_add,←body_add,show count (k+2)+6=count (k+1+2) by unfold count;omega] at z
    exact z.trans (wraps b q)

theorem seen (k : Nat) (b q : Bool) (v : Word) :
    let w := stock 0 b (body b (state b q v) (count k))
    (forward w (moment b q)).take (mark b q).length=mark b q := by
  let j : Fin 3 := ⟨min k 2,by omega⟩
  have p : (body b (state b q v) (count k)).take 24=memoryAt j.val b q := by
    rw [body_take b (count k) (base24 b q v)]
    change memoryAt k b q=memoryAt (min k 2) b q
    by_cases l : k≤2
    · rw [Nat.min_eq_left l]
    rw [Nat.min_eq_right (by omega)]
    exact by simpa [Nat.sub_add_cancel (by omega : 2≤k)] using plateau (k-2) b q
  have h : (stock 0 b (body b (state b q v) (count k))).take 30=
      stock 0 b (memoryAt j.val b q) := by
    change false::false::true::true::false::b::(body b (state b q v) (count k)).take 24=_
    rw [p]
    rfl
  have l : (mark b q).length+moment b q≤30 := by cases b <;> cases q <;> decide
  dsimp only
  rw [←forward_take,←Nat.min_eq_left l,←List.take_take,h,forward_take]
  exact stamps j b q

end Rule30.WriteChain.Strip.Launch.Pins
