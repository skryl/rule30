import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderHigh

/-! Terminal propagation and verification of prefix certificates.
Auxiliary bits are free whenever the proof branches over their values. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
open Carrier (Agree ray)
open Plan.Packed (join join_left join_right bit pack pack_bit pack_lt ones ones_bit)

def cycle (b : Block) := drop (Latch.stroke.foldl push b)

def run (b : Block) : Nat → Block
  | 0 => b
  | n+1 => cycle (run b n)

def extra (b : Block) (k v : Nat) : Block := ⟨b.width+k,join 1 b.width b.word v⟩

def showsBlock (b c : Block) : Bool :=
  decide (c.width≤b.width) && ((b.word &&& ones c.width)==(c.word &&& ones c.width))

structure Forces (b c : Block) (m : Nat) : Prop where
  use : ∀{x : Row} {q : Bool},valid x [] q → Exact x b → Exact (Wake.view x m) c

variable {b c a : Block} {x : Row} {q : Bool} {m n : Nat}

private theorem oneTick {u : Commands.Op} (g : Agree 0 x terminal)
    (n : Nat) (r : head (ray terminal n)=u) (h : Exact (ray x n) b) :
    Exact (ray x (n+1)) (push b u) := by
  rw [Carrier.add]
  apply carried h
  rw [head,g.after n _ (by decide),g.after n _ (by decide)]
  exact r

theorem one (h : valid x [] q) (g : Exact x b) : Exact (Wake.view x 1) (cycle b) := by
  have f : Agree 0 x terminal := h.1
  have a : Exact (ray x 0) b := by
    rw [show ray x 0=x by funext k;simp [ray,Rule30.run]]
    exact g
  have z1 := oneTick (u:=(false,false)) f 0 rfl a
  have z2 := oneTick (u:=(false,true)) f 1 rfl z1
  have z3 := oneTick (u:=(false,true)) f 2 rfl z2
  have z4 := oneTick (u:=(true,true)) f 3 rfl z3
  have z5 := oneTick (u:=(false,false)) f 4 rfl z4
  exact dropped z5

theorem many (h : valid x [] q) (g : Exact x b) (m : Nat) :
    Exact (Wake.view x m) (run b m) := by
  induction m with
  | zero => rw [Wake.zero];exact g
  | succ m ih => rw [←Wake.plus];exact one (endless h m) ih

theorem shrink (g : Exact x b) (e : showsBlock b c=true) : Exact x c := by
  simp only [showsBlock,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  intro i l
  have f := congrArg (fun v : Nat => v.testBit i) e.2
  simp only [Nat.testBit_and,ones_bit,decide_eq_true l,Bool.and_true] at f
  exact (g i (Nat.lt_of_lt_of_le l e.1)).trans f

def bits (x : Row) (b : Block) (k : Nat) : Fin (2^k) :=
  ⟨pack (fun i : Nat => x (↑(b.width+i:Nat)+1)) k,pack_lt _ _⟩

theorem longer (g : Exact x b) (k : Nat) : Exact x (extra b k (bits x b k).val) := by
  intro j l
  change j<b.width+k at l
  change x (↑j+1)=(join 1 b.width b.word (bits x b k).val).testBit j
  by_cases a : j<b.width
  · have u := join_left (L:=1) (j:=0) (x:=b.word) (y:=(bits x b k).val) (by decide) a
    simp only [bit,Nat.one_mul,Nat.add_zero] at u
    exact (g j a).trans u.symm
  have u := join_right (L:=1) (j:=0) (x:=b.word) (y:=(bits x b k).val) (n:=b.width)
    (i:=j) (by omega)
  simp only [bit,Nat.one_mul,Nat.add_zero] at u
  rw [u,bits,pack_bit,decide_eq_true (by omega : j-b.width<k),Bool.true_and,
    Nat.add_sub_of_le (by omega)]

theorem certify (k : Nat) (r : ∀v : Fin (2^k), showsBlock (run (extra b k v.val) m) c=true) :
    Forces b c m :=
  ⟨fun h g => shrink (many h (longer g k) m) (r _)⟩

theorem Forces.thenRun (f : Forces a b n) (g : Forces b c m) : Forces a c (n+m) := by
  constructor
  intro x q h e
  rw [←Wake.plus]
  exact g.use (endless h n) (f.use h e)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.High
