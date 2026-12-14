import Rule30.WatchTreeSound

/-!
An eight-bit state suffices to emit the next bit of a pass.
The first four output positions have already been compared.
-/
namespace Rule30.Watched.Control.Edge.Descent.Tree

def AgreeAbove (d x y : Nat) : Prop :=
  ∀ i, d ≤ i → x.testBit i=y.testBit i

theorem moves {d x y : Nat} (h : AgreeAbove d x y) (c b : Bool) :
    AgreeAbove (d+1) (tick c x) (tick b y) := by
  intro i hi
  cases i with
  | zero => omega
  | succ i =>
    rw [tick_next,tick_next,h _ (by omega),h (i+1) (by omega),h (i+2) (by omega)]

theorem drop_tick (x s : Nat) (c : Bool) :
    (tick c x) >>> (s+1)=tick (x.testBit s) (x >>> (s+1)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero =>
    rw [Nat.testBit_shiftRight,Nat.add_zero,tick_next,tick_zero]
    simp [Nat.testBit_shiftRight]
  | succ i =>
    rw [Nat.testBit_shiftRight,←Nat.add_assoc,tick_next,tick_next]
    simp only [Nat.testBit_shiftRight,Nat.add_assoc]

theorem drop_pass (x s : Nat) :
    pass x >>> (s+4)=pass (x >>> s) >>> 4 := by
  cases s with
  | zero => simp
  | succ s =>
    rw [Nat.shiftRight_add]
    change tick true (tick true (tick true (tick false x))) >>> (s+1) >>> 4=_
    rw [drop_tick _ s,drop_tick _ s,drop_tick _ s,drop_tick _ s]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact moves (moves (moves (moves (show AgreeAbove 0 (x >>> (s+1)) (x >>> (s+1))
      from fun _ _ => rfl) _ _) _ _) _ _) _ _ _ (by omega)

def output (v x : Nat) := pass (v+256*x) >>> 4

set_option maxHeartbeats 2000000 in
theorem lookup (v : Nat) : stencil v=(pass v).testBit 4 := by
  have table : ∀ i : Fin 512, mask.testBit i.val=(pass i.val).testBit 4 := by
    decide +kernel
  have e := act_match 3 (initial v (5+3+1))
  exact (table ⟨v%512,by omega⟩).trans (e 4 (by decide)).symm

theorem bit (v x : Nat) :
    (output v x).testBit 0=stencil (v+256*(x%2)) := by
  have e : Match (v+256*x) (v+256*(x%2)) 9 := by
    have eq : (v+256*x)%512=(v+256*(x%2))%512 := by omega
    intro j hj
    exact (initial _ 9 j hj).trans (by rw [eq];exact (initial _ 9 j hj).symm)
  rw [output,Nat.testBit_shiftRight,lookup]
  exact act_match 3 e _ (by decide)

theorem next (v x : Nat) :
    output v x >>> 1=output ((v+256*(x%2)) >>> 1) (x >>> 1) := by
  rw [output,←Nat.shiftRight_add,Nat.add_comm 4 1,drop_pass,output]
  congr 2
  simp only [Nat.shiftRight_eq_div_pow]
  omega

end Rule30.Watched.Control.Edge.Descent.Tree
