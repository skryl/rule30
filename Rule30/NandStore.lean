import Rule30.Writeback
import Rule30.Packet

/-!
Recurrent NAND storage on blank tails.

In the frame moving right, gate n occupies seven cells ending at address
-6n at time 3n. Its output three ticks later is the operand at the next
address. Each adjacent pair of windows shares one endpoint.

Every finite prefix of one seed recurs with its full program. Changing
one command in a diagnostic copy changes that command on all subsequent
passes of the prefix. The other command sites continue to supply their
original values.
-/
namespace Rule30.NandStore
open Pulse Packet Plan.Packed Writeback

abbrev Program := Nat → Bool

def addr (n : Nat) : Int := -6*n
def stamp (n : Nat) := 3*n
def period (m : Nat) := delay 0 (6*m)
def nand (a b : Bool) := !(a && b)
def eval (a : Bool) (w : Program) : Nat → Bool
  | 0 => a
  | n+1 => nand (eval a w n) (w n)

def gate (a b : Bool) : Nat := 8 + 16*b.toNat + 64*a.toNat
def At (x : Row) (n : Nat) (a b : Bool) := Has x (addr n-6) 7 (gate a b)

variable {x y : Row} {a b : Bool} {w : Program} {m n i j : Nat}

theorem At.data (h : At x n a b) : x (addr n) = a := by
  have eq := h 6 (by decide)
  rw [show addr n-6+↑(6:Nat) = addr n by omega] at eq
  cases a <;> cases b <;> simpa [gate] using eq.symm

theorem At.command (h : At x n a b) : x (addr n-2) = b := by
  have eq := h 4 (by decide)
  rw [show addr n-6+↑(4:Nat) = addr n-2 by omega] at eq
  cases a <;> cases b <;> simpa [gate] using eq.symm

theorem At.guard (h : At x n a b) : x (addr n-3) = true := by
  have eq := h 3 (by decide)
  rw [show addr n-6+↑(3:Nat) = addr n-3 by omega] at eq
  cases a <;> cases b <;> simpa [gate] using eq.symm

theorem At.next (h : At x n a b) :
    cell x 3 (addr (n+1)) = nand a b := by
  have v := Has.after (m:=1) h 3 (by decide) 0 (by decide)
  unfold cell
  rw [show addr (n+1)+↑(3:Nat) = addr n-6+↑(3:Nat)+↑(0:Nat) by unfold addr;omega,
    ← v]
  cases a <;> cases b <;> decide +kernel

def set (x : Row) (n : Nat) (z : Bool) := put x (addr n-2) z

theorem At.set (h : At x n a b) (z : Bool) : At (NandStore.set x n z) n a z := by
  intro k hk
  rw [NandStore.set,put,← h k hk]
  have e : addr n-6+↑k = addr n-2 ↔ k=4 := by omega
  simp only [e]
  let u : Fin 7 := ⟨k,hk⟩
  have ok (i : Fin 7) (a b z : Bool) : (gate a z).testBit i.val =
      if i.val = 4 then z else (gate a b).testBit i.val := by decide +revert +kernel
  exact ok u a b z

/-- The marker immediately left of an edited command erases the
difference along the fastest left-going diagonal. -/
theorem At.shield (h : At x n a b) (z : Bool) (t : Nat)
    (j : Int) (hj : j + 2*↑(t+1:Nat) ≤ addr n-2) :
    cell (NandStore.set x n z) (t+1) j = cell x (t+1) j := by
  induction t generalizing j with
  | zero =>
    have eq (i : Int) (hi : i < addr n-2) : NandStore.set x n z i = x i :=
      if_neg (by omega)
    simp only [tick,start,eq j (by omega),eq (j+1) (by omega)]
    by_cases boundary : j+2 = addr n-2
    · rw [show j+1 = addr n-3 by omega,h.guard]
      simp
    rw [eq _ (by omega)]
  | succ t ih =>
    rw [tick,tick x,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

structure Ready (x : Row) (m : Nat) (a : Bool) (w : Program) : Prop where
  blank : Blank x 0
  start : x 0 = a
  windows : ∀ i < m, At (cell x (stamp i)) i (eval a w i) (w i)

theorem Ready.answer (h : Ready x m a w) (i : Nat) (hi : i ≤ m) :
    cell x (stamp i) (addr i) = eval a w i := by
  cases i with
  | zero => simpa [addr,stamp,eval] using h.start
  | succ i =>
    rw [stamp,Nat.mul_succ,step_rows]
    exact (h.windows i hi).next

theorem Ready.physical (h : Ready x m a w) (i : Nat) (hi : i < m) :
    run x (3*i) (-3*i) = eval a w i ∧
    run x (3*i) (-3*i-2) = w i ∧
    run x (3*(i+1)) (-3*↑(i+1:Nat)) = nand (eval a w i) (w i) := by
  have v := h.windows i hi
  have p := v.data
  have q := v.command
  have r := h.answer (i+1) hi
  unfold cell addr stamp at p q r
  rw [show -6*(i:Int)+↑(3*i:Nat) = -3*i by omega] at p
  rw [show -6*(i:Int)-2+↑(3*i:Nat) = -3*i-2 by omega] at q
  rw [show -6*↑(i+1:Nat)+↑(3*(i+1):Nat) = -3*↑(i+1:Nat) by omega] at r
  exact ⟨p,q,r⟩

theorem Ready.congr (h : Ready x m a w) (e : Same (6*m) y x) : Ready y m a w := by
  constructor
  · intro j hj
    rw [e _ (by omega),h.blank _ hj]
  · rw [e _ (by omega),h.start]
  intro i hi k hk
  rw [e.after _ _ (by unfold addr;omega)]
  exact h.windows i hi k hk

theorem Ready.again (h : Ready x m a w) (k : Nat) :
    Ready (cell x (k*period m)) m a w := by
  apply h.congr
  induction k with
  | zero => intro j _;simp
  | succ k ih =>
    intro j hj
    have z : Blank x (↑(0:Nat)) := h.blank
    rw [Nat.succ_mul,period,periodic z _ (6*m) j hj]
    exact ih j hj

/-- The finite seed is 110a at sites -3 through 0. All its
unwritten commands are 1. -/
def initial (a : Bool) : Row := fun j =>
  if j = 0 then a else decide (j = -3 ∨ j = -2)

def fresh : Program := fun _ => true

theorem finite (a : Bool) (j : Int) (outside : j < -3 ∨ 0 < j) : initial a j = false := by
  simp [initial,show j ≠ 0 by omega,show j ≠ -3 by omega,show j ≠ -2 by omega]

private theorem new_cells (x : Row) (n : Nat) (h : ∀ j < -3, x j = false)
    (j : Int) (hj : j < addr n-3) : cell x (stamp n) j = false := by
  have f (t : Nat) (k : Int) (hk : k+2*(t:Int) < -3) : cell x t k = false := by
    induction t generalizing k with
    | zero => exact (start _ _).trans (h _ (by omega))
    | succ t ih =>
      rw [tick,ih _ (by omega),ih _ (by omega),ih _ (by omega)]; rfl
  exact f _ j (by unfold stamp; unfold addr at hj;omega)

theorem advancing (a : Bool) (n : Nat) :
    At (cell (initial a) (stamp n)) n (eval a fresh n) true := by
  induction n with
  | zero =>
    have eq : cell (initial a) (stamp 0) = initial a := by funext i; simp [stamp]
    rw [eq]
    intro k hk
    let u : Fin 7 := ⟨k,hk⟩
    have ok (v : Fin 7) (a : Bool) :
        (gate (eval a fresh 0) true).testBit v.val = initial a (addr 0-6+↑v.val) := by
      decide +revert +kernel
    exact ok u a
  | succ n ih =>
    let y := cell (initial a) (stamp n)
    have pad : Has y (addr n-12) 6 0 := by
      intro k hk
      rw [Nat.zero_testBit]
      exact (new_cells _ n (fun j hj => finite a j (.inl hj)) _ (by omega)).symm
    have full := pad.append (b:=gate (eval a fresh n) true) (m:=7)
      (by rw [show addr n-12+↑(6:Nat) = addr n-6 by omega]; exact ih)
    have ok (b : Bool) :
        agree 7 (evolve (join 1 6 0 (gate b true)) 3) (gate (nand b true) true) = true := by
      decide +revert +kernel
    have r := (full.after (m:=7) 3 (by decide)).replace (Nat.le_refl _) (ok _)
    rw [stamp,Nat.mul_succ,step_rows]
    intro k hk
    rw [eval,show fresh n = true from rfl,r k hk,cell,show addr n-12+↑(3:Nat)+↑k = addr (n+1)-6+↑k+↑(3:Nat) by
      unfold addr;omega]
    rfl

theorem launch (a : Bool) (m : Nat) : Ready (initial a) m a fresh := by
  refine ⟨fun j hj => finite _ _ (.inr hj),?_,fun i _ => advancing a i⟩
  simp [initial]

end Rule30.NandStore
