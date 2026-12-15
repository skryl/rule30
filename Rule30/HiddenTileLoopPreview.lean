import Rule30.HiddenTileLoopWrite

/-! Arbitrarily long exact finite previews avoid computing the
large western spatial period. The crop is beyond every required
light cone, including the output 48 ticks after the last probe. -/
namespace Rule30.HiddenTile.Loop
open Buffer (Command tone)

def crop (s : Program) : Nat → Row
  | 0 => fun _ => false
  | n+1 => load s (crop (next s) n)

theorem bounded (s : Program) (n : Nat) (i : Int) (h : -971*↑n≤i) :
    crop s n i=material s i := by
  induction n generalizing i s with
  | zero =>
    rw [unfoldRow s,crop,load,Buffer.paint,if_neg (by omega)]
    symm
    apply Nat.testBit_lt_two_pow
    apply Nat.lt_of_lt_of_le (Balance.small _ _)
    apply Nat.pow_le_pow_right (by decide)
    rw [Buffer.line,Pace.width_append,(Pace.sizes _).1,show Pace.width [.middle]=78 by decide]
    omega
  | succ n ih =>
    rw [crop,unfoldRow s]
    apply loadEq
    intro j l
    exact ih _ _ (by omega)

def edge (n : Nat) : Int := -65-971*↑n

def preview (s : Program) (n : Nat) (b : Bool) : Row := fun i =>
  if i<edge n then false else
  if i< -65 then Restart.under (tone false) (-17) 48 (shift (-17) (crop s n)) i else
  if i<0 then (Buffer.word false).testBit (i+65).toNat else
  if i=5 then b else (0xa0a9ca53f4 : Nat).testBit i.toNat

theorem exactRow (s : Program) (n : Nat) (b : Bool) (i : Int) (h : edge n≤i) :
    preview s n b i=launch s b i := by
  rw [preview,if_neg (by omega)]
  have g (k : Int) (l : k≠5) : launch s b k=high s k := by
    cases b <;> simp [launch,Register.set,l]
  by_cases e : i=5
  · subst i
    rw [if_neg (by decide),if_neg (by decide),if_pos rfl]
    cases b <;> rfl
  rw [g i e,high,if_neg e]
  split
  · rename_i l
    unfold low
    apply Curtain.Stream.underEq _ _ _ _ (by omega)
    intro j z
    apply bounded
    unfold edge at h
    omega
  rfl

theorem cone (s : Program) (n : Nat) (b : Bool) (t : Nat) (i : Int)
    (l : edge n≤i-↑t) : run (preview s n b) t i=run (launch s b) t i := by
  apply light_cone
  intro j h _
  exact exactRow _ _ _ _ (by omega)

theorem samples (s : Program) (b : Bool) (n i : Nat) (h : i<n) :
    let x := preview s n b
    run x (probe i) (site i)=(carry s b i || (s i).data) ∧
    run x (probe i+48) (site i-17)=carry s b (i+1) := by
  dsimp only
  have f := (reached s b i).ready.live
  rw [←run_add,←run_add,show time i+782=probe i by unfold time probe;omega,
    show time i+830=probe i+48 by unfold time probe;omega] at f
  rw [cone _ _ _ _ _ (by unfold edge site port probe;omega),
    cone _ _ _ _ _ (by unfold edge site port probe;omega),carry,site,
    show port i-119-17=port i-136 by omega]
  rw [show atStep s i 0=s i by rfl] at f
  exact f

end Rule30.HiddenTile.Loop
