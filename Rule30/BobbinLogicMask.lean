import Rule30.BobbinLogicReel

/-! A short five-way test. At most nine high positions suffice for any
Boolean function of the entering write phase. By six further sweeps the
chosen queue is empty or is already growing at phase four. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel
set_option Elab.async false

def key (a b c d e : Bool) : Fin 32 :=
  ⟨a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat + 16*e.toNat,by
    have h : ∀ x : Bool, x.toNat ≤ 1 := by decide
    have := h a; have := h b; have := h c; have := h d; have := h e
    omega⟩

def index (f : Digit → Bool) := key (f 0) (f 1) (f 2) (f 3) (f 4)

theorem lookup (f : Digit → Bool) (p : Digit) :
    (index f).val.testBit p.val = f p := by
  have h : ∀ (a b c d e : Bool) (q : Digit),
      (key a b c d e).val.testBit q.val = [a,b,c,d,e][q.val]! := by decide +kernel
  rw [index,h]
  have l : ∀ q : Digit, q=0 ∨ q=1 ∨ q=2 ∨ q=3 ∨ q=4 := by decide
  rcases l p with rfl|rfl|rfl|rfl|rfl <;> rfl

def mask (m : Fin 32) : Tape :=
  [[0,3,3,2,2,0,4],
   [4,2,2],
   [1,3,3,4,3,3,1],
   [1,2,2,1,4,0,0,0],
   [2,3,4,3,3,1],
   [2,3,0,3,3,1],
   [3,2,3,3,0,1,2],
   [0,0,1,2,4],
   [0,4,3,3,1],
   [0,0,3,3,0],
   [0,0,3,3,1],
   [0,0,0,1,4],
   [2,3,3,0,1,2],
   [3,1,3,3,0,0,1,4],
   [3,3,1,3,3,0,1,2,4],
   [0,0,0,4],
   [3,4,2,2],
   [1,1,0,3,0],
   [1,3,3,0,3,3,1],
   [2,3,0,1,2,4],
   [2,3,0,3,3,0],
   [2,3,0,0,1,4],
   [3,3,1,3,3,0,0,1,4],
   [2,3,0,0,4],
   [0,3,0,1,2],
   [1,3,3,0,1,2,4],
   [1,3,3,0,0,1,4],
   [1,3,3,0,0,4],
   [3,1,3,3,0,1,2,4],
   [3,1,3,3,0,0,4],
   [3,3,1,3,3,0,0,4],
   []][m.val]!

theorem small (m : Fin 32) : (mask m).length ≤ 9 := by decide +revert

def count (w : Tape) := (w.filter (· != 1)).length

def chosen (b : Bool) (s : State) : Prop := if b then s.ones = []
  else s.write = 4 ∧ Spool.safe false s.ones ∧ 0 < count s.ones

instance (b : Bool) (s : State) : Decidable (chosen b s) := by
  unfold chosen
  split <;> infer_instance

def applyFast (s : State) : Nat → State
  | 0 => s
  | n+1 =>
    let u := applyFast s n
    Exact.sendFast u.write u.ones

theorem applyFast_ok (s : State) (n : Nat) : applyFast s n = turns s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [applyFast,ih,Exact.sendFast.eq]; rfl

set_option maxHeartbeats 4000000 in
theorem mask_ok (m : Fin 32) (p : Digit) :
    chosen (m.val.testBit p.val) (turns ⟨p,mask m⟩ 6) := by
  rw [←applyFast_ok]
  decide +revert +kernel

theorem select (f : Digit → Bool) (p : Digit) :
    chosen (f p) (turns ⟨p,mask (index f)⟩ 6) := by
  rw [←lookup f p]
  exact mask_ok _ _

end Rule30.ForwardLoom.Bobbin.Fifo.Reel
