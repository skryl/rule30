import Rule30.GridRevisitPhaseForkCounterStep

/-!
Both operands are set by disjoint regions of a fixed-width instruction.
Only the bit chosen by the current generated zero flag contributes to
the update. Every block starts in the same phase, including after a
positive count has delayed the pulse for an unknown number of periods.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Counter
open HiddenFollow HiddenFollow.Phase HiddenTile
open Pair (Bits)

abbrev Program := Nat → Cmd

def bit (a : Cmd) (i : Nat) : Bool :=
  if i<1194 then (body true 24).testBit (1193-i)
  else if i<4773 then (slab a.positive 37).testBit (4772-i)
  else if i<5511 then (bits Xor.pad 37).testBit (5510-i)
  else if i<6705 then (body true 109).testBit (6704-i)
  else if i<10284 then (Xor.slab true 122).testBit (10283-i)
  else if i<11022 then (bits Xor.pad 122).testBit (11021-i)
  else if i<12216 then (body true 194).testBit (12215-i)
  else if i<24442 then (bits (path (!a.zero)) 207).testBit (24441-i)
  else if i<25636 then (body true 207).testBit (25635-i)
  else if i<29215 then (Xor.slab false 220).testBit (29214-i)
  else if i<29953 then (bits Xor.pad 220).testBit (29952-i)
  else (bits Xor.pad 292).testBit (30690-i)

def stock (v : Program) : Row := fun r =>
  let i := (-1-r).toNat
  bit (v (i/30691)) (i%30691)

def tag : Bits := fun i => decide (i=0)
def machine (q : Bits) (v : Program) := launch 0 (stock v) q tag
def ray (n : Nat) : Int := -30691*↑n
def Field (x : Row) (j : Int) (a : Cmd) := ∀i : Nat,i<30691 → x (j-1-↑i)=bit a i

variable {x : Row} {j : Int} {a : Cmd}

theorem field (q : Bits) (v : Program) (n : Nat) :
    Field (machine q v) (ray n) (v n) := by
  intro i l
  rw [machine,Fork.west _ _ _ _ _ (by unfold ray;omega),stock,
    show (-1-(ray n-1-↑i)).toNat/30691=n by unfold ray;omega,
    show (-1-(ray n-1-↑i)).toNat%30691=i by unfold ray;omega]

private theorem piece (h : Field x j a) {k : Int} {n w : Nat} (endAt : Nat)
    (l : n≤endAt) (r : endAt≤30691) (e : k=j-↑endAt)
    (g : ∀i,i<n → bit a (endAt-1-i)=w.testBit i) :
    Strip x k n w := by
  intro i u
  rw [show k+↑i=j-1-↑(endAt-1-i:Nat) by omega,h _ (by omega)]
  exact g i u

set_option maxHeartbeats 3000000 in
theorem Field.block (h : Field x j a) : Block x j a := by
  refine ⟨⟨⟨?_,trivial⟩,?_,?_⟩,⟨⟨?_,trivial⟩,?_,?_⟩,
    ⟨⟨?_,trivial⟩,?_,trivial⟩,⟨⟨?_,trivial⟩,?_,?_⟩,?_⟩
  · apply piece h 1194 (by decide) (by decide) (by rfl)
    intro i l
    change i<1194 at l
    rw [bit,if_pos (by omega),show 1193-(1194-1-i)=i by omega]
  · apply piece h 4773 (by decide) (by decide) (by omega)
    intro i l
    rw [bit,if_neg (by omega),if_pos (by omega),show 4772-(4773-1-i)=i by omega]
  · unfold Fetch.Stock
    rw [show width Xor.pad=738 by rfl]
    apply piece h 5511 (by decide) (by decide) (by omega)
    intro i l
    rw [bit,if_neg (by omega),if_neg (by omega),if_pos (by omega),show 5510-(5511-1-i)=i by omega]
  · rw [show span true=1194 by rfl]
    apply piece h 6705 (by decide) (by decide) (by omega)
    intro i l
    rw [bit,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
      show 6704-(6705-1-i)=i by omega]
  · apply piece h 10284 (by decide) (by decide) (by omega)
    intro i l
    rw [bit,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_pos (by omega),show 10283-(10284-1-i)=i by omega]
  · unfold Fetch.Stock
    rw [show width Xor.pad=738 by rfl]
    apply piece h 11022 (by decide) (by decide) (by omega)
    intro i l
    rw [bit,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_pos (by omega),show 11021-(11022-1-i)=i by omega]
  · rw [show span true=1194 by rfl]
    apply piece h 12216 (by decide) (by decide) (by omega)
    intro i l
    rw [bit,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_pos (by omega),show 12215-(12216-1-i)=i by omega]
  · unfold Fetch.Stock
    rw [show a.op.tiles=path (!a.zero) by rfl,(dimensions _).1]
    apply piece h 24442 (by decide) (by decide) (by omega)
    intro i l
    rw [bit,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_pos (by omega),
      show 24441-(24442-1-i)=i by omega]
  · rw [show span true=1194 by rfl]
    apply piece h 25636 (by decide) (by decide) (by omega)
    intro i l
    rw [bit,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_pos (by omega),show 25635-(25636-1-i)=i by omega]
  · apply piece h 29215 (by decide) (by decide) (by omega)
    intro i l
    rw [bit,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_pos (by omega),show 29214-(29215-1-i)=i by omega]
  · unfold Fetch.Stock
    rw [show width Xor.pad=738 by rfl]
    apply piece h 29953 (by decide) (by decide) (by omega)
    intro i l
    rw [bit,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_pos (by omega),show 29952-(29953-1-i)=i by omega]
  · unfold Fetch.Stock
    rw [show width Xor.pad=738 by rfl]
    apply piece h 30691 (by decide) (by decide) (by omega)
    intro i l
    rw [bit,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
      if_neg (by omega),if_neg (by omega),if_neg (by omega),show 30690-(30691-1-i)=i by omega]

set_option exponentiation.threshold 13000 in
theorem Field.pins (h : Field x j a) :
    x (j-18833)=a.zero ∧ x (j-4058)=a.positive := by
  rw [show j-18833=j-1-↑(18832:Nat) by omega,show j-4058=j-1-↑(4057:Nat) by omega,
    h _ (by decide),h _ (by decide)]
  cases a with
  | mk u v => cases u <;> cases v <;> decide +kernel

theorem left (q : Bits) (v : Program) (m : Nat) (a : Cmd)
    (h : ∀ n,m≤n → v n=a) (r : Int) (l : r<ray m) :
    machine q v r=bit a ((-1-r).toNat%30691) := by
  unfold ray at l
  rw [machine,Fork.west _ _ _ _ _ (by omega),stock,h _ (by omega)]

theorem right (q : Bits) (v : Program) (m : Nat) (h : ∀n,m≤n → q n=false)
    (r : Int) (l : home 0 (m+2)≤r) :
    machine q v r=(record false).testBit ((r-3159).toNat%12226) := by
  have e : ∀n,m+1≤n → q n=false ∧ tag n=false :=
    fun n e => ⟨h n (by omega),by rw [tag,decide_eq_false (by omega)]⟩
  simpa [machine] using Fork.east 0 (stock v) q tag (m+1) e r l

end Rule30.Grid.Revisit.PhaseCounter.Fork.Counter
