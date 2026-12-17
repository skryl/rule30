import Rule30.GridWireHead

/-!
A literal tape follows the moving counter. At the fixed site the
next one or two samples receive previously unseen tape bits. The
operand can include information generated earlier. Even so, changing
the newly arrived literal bit alone flips the operand. The selector
itself also comes from the tape, one position earlier.
-/
namespace Rule30.Grid.Wire.Head
open Count (Bits start origin)

def phase (n k : Nat) := 4*n+6+k
def differs (w v : Digits) (k : Nat) := w k≠v k ∧ ∀ j<k,w j=v j
def flip (w : Digits) (k : Nat) : Digits := fun i => if i=k then !w k else w i
def finite (w : List Bool) : Digits :=
  fun i => if h : i<w.length then w[i] else decide (i%2=1)

theorem flipped (w : Digits) (k : Nat) : differs w (flip w k) k := by
  refine ⟨by simp [flip],?_⟩
  intro j l
  rw [flip,if_neg (by omega)]

theorem location (n k : Nat) : origin n-6-↑k= -31-↑(phase n k) := by
  unfold origin site phase
  omega

theorem fixed_west (n : Nat) (a : Bits) (w : List Bool)
    (i : Int) (l : i≤origin n-6-↑w.length) : start n a (finite w) i=pad i := by
  rw [Count.trailing _ _ _ _ (by omega),finite,dif_neg (by omega),pad]
  simp only [decide_eq_decide]
  unfold origin site at *
  omega

theorem through_packet (n : Nat) (a : Bits) (w v : Digits)
    (i : Int) (l : origin n-6<i) : start n a w i=start n a v i := by
  by_cases e : origin n<i
  · rw [Count.ahead _ _ _ _ e,Count.ahead _ _ _ _ e]
  have h : origin n-5≤i := by omega
  rcases show i=origin n ∨ i=origin n-1 ∨ i=origin n-2 ∨ i=origin n-3 ∨
      i=origin n-4 ∨ i=origin n-5 by omega with h|h|h|h|h|h <;>
    rw [h] <;> simp (disch := omega) only [start,if_neg,if_pos,ite_true]

theorem first_change (n : Nat) (a : Bits) {w v : Digits} {k : Nat} (h : differs w v k) :
    Rightmost (start n a w) (start n a v) (-31-↑(phase n k)) := by
  rw [←location]
  constructor
  · rw [Count.literal,Count.literal]
    exact h.1
  intro i l
  by_cases e : i≤origin n-6
  · rw [Count.trailing _ _ _ _ e,Count.trailing _ _ _ _ e,h.2 _ (by omega)]
  exact through_packet _ _ _ _ _ (by omega)

theorem observed (n : Nat) (a : Bits) {w v : Digits} {k : Nat} (h : differs w v k) :
    (∀ t<phase n k,run (start n a w) t (-31)=run (start n a v) t (-31)) ∧
      run (start n a w) (phase n k) (-31)≠run (start n a v) (phase n k) (-31) := by
  let p := first_change n a h
  refine ⟨fun t l => (p.after t).2 _ (by omega),?_⟩
  have q := p.after (phase n k)
  rw [Int.sub_add_cancel] at q
  exact q.1

/-- Every literal digit controls the following selector. No future
data needs to agree. All earlier instruction choices remain the same. -/
theorem chosen (n : Nat) (a : Bits) {w v : Digits} {k : Nat} (h : differs w v k) :
    let x := start n a w
    let y := start n a v
    (∀ t≤phase n k,lag (run x t) (-31)=lag (run y t) (-31)) ∧
      lag (run x (phase n k+1)) (-31)≠lag (run y (phase n k+1)) (-31) := by
  dsimp only
  have p := first_change n a h
  constructor
  · intro t l
    rw [lag,lag,(p.after t).2 _ (by omega)]
  have g := (p.after (phase n k+1)).1
  rw [show -31-↑(phase n k)+↑(phase n k+1:Nat)=(-31:Int)+1 by omega] at g
  exact (show ∀ b c : Bool,b≠c → (if b then (2:Nat) else 1)≠(if c then 2 else 1)
    by decide) _ _ g

/-- A change in the next unread digit reverses the actual XOR operand
and the result. The selector, current value and all earlier samples are
identical. The operand need not be the unmodified literal digit. -/
theorem fresh (n : Nat) (a : Bits) (w v : Digits) (k : Nat)
    (h : differs w v (k+lag (run (start n a w) (phase n k)) (-31))) :
    let x := start n a w
    let y := start n a v
    let t := phase n k
    let r := lag (run x t) (-31)
    lag (run y t) (-31)=r ∧
      (∀ u<t+r,run x u (-31)=run y u (-31)) ∧
      operand (run x t) (-31)≠operand (run y t) (-31) ∧
      run x (t+r) (-31)≠run y (t+r) (-31) := by
  let x := start n a w
  let y := start n a v
  let t := phase n k
  let r := lag (run x t) (-31)
  have e : phase n (k+r)=t+r := by unfold t phase;omega
  have p : 0<r := (bounds (run x t) (-31)).1
  have q := observed n a h
  have z := (chosen n a h).1 t (by change t≤phase n (k+r);omega)
  change r=lag (run y t) (-31) at z
  change (∀ u<phase n (k+r),run x u (-31)=run y u (-31)) ∧
    run x (phase n (k+r)) (-31)≠run y (phase n (k+r)) (-31) at q
  rw [e] at q
  refine ⟨z.symm,q.1,?_,q.2⟩
  intro b
  apply q.2
  have f := execute y (-31) t
  rw [←z] at f
  have d := execute x (-31) t
  rw [q.1 t (by omega),b] at d
  exact d.trans f.symm

end Rule30.Grid.Wire.Head
