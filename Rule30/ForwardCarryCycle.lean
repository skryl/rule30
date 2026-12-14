import Rule30.ForwardCarryVisit

/-!
An exact four-bit return map. The map may differ between addresses,
but it is a permutation at every address. The representation is in
literal rays, and all replacements obey the same return law.
-/
namespace Rule30.ForwardCarry
open RingScan ForwardReach
open ForwardWall (Through flipSite earlier)

def insert (y : Bool) (i t : Nat) (v : Cells) :=
  ForwardReach.replace (steps (seed y) t) (station y i).d v

def forward (y : Bool) (i t : Nat) (v : Cells) :=
  (station y i).read (steps (insert y i t v) (period i))

def inverse (y : Bool) (i t : Nat) (v : Cells) :=
  (station y i).read (passes (insert y i t v) (period i))

def recover (y : Bool) (i t : Nat) (v : Cells) : Nat → Cells
  | 0 => v
  | k+1 => inverse y i t (recover y i t v k)

variable {x z : Tape} {y : Bool} {i k t : Nat} {v : Cells}

theorem inserted (y : Bool) (i t : Nat) (v : Cells) :
    On y i t (insert y i t v) ∧ (station y i).read (insert y i t v)=v :=
  replaced _ _ _

theorem On.exact (h : On y i t x) :
    Through x (insert y i t ((station y i).read x)) ((station y i).d+4) := by
  let g := station y i
  change Through x (ForwardReach.replace (steps (seed y) t) g.d (g.read x)) (g.d+4)
  intro j b
  by_cases p : j≤g.d
  · exact (h _ p).trans ((replaced _ _ _).1 _ p).symm
  rcases (show j=g.d+1 ∨ j=g.d+2 ∨ j=g.d+3 ∨ j=g.d+4 by omega) with a|a|a|a <;>
    simp [ForwardReach.replace,Gate.read,cells,a]

theorem On.forward (h : On y i t x) :
    (station y i).read (steps x (period i))=
      ForwardCarry.forward y i t ((station y i).read x) :=
  cells_same (h.exact.time _)

theorem On.inverse (h : On y i t x) :
    (station y i).read (passes x (period i))=
      ForwardCarry.inverse y i t ((station y i).read x) := by
  apply cells_same
  apply backward (t:=period i)
  rw [cancel,cancel]
  exact h.exact

theorem On.previous (h : On y i t x) : On y i t (passes x (period i)) := by
  apply backward (t:=period i)
  rw [cancel]
  have b := (antiperiod y i t).before
  rw [steps_add] at b
  exact fun j a => (h j a).trans (b j a).symm

theorem forward_inverse (y : Bool) (i t : Nat) (v : Cells) :
    forward y i t (inverse y i t v)=v := by
  obtain ⟨a,b⟩ := inserted y i t v
  unfold inverse
  rw [←a.previous.forward,cancel,b]

theorem inverse_forward (y : Bool) (i t : Nat) (v : Cells) :
    inverse y i t (forward y i t v)=v := by
  obtain ⟨a,b⟩ := inserted y i t v
  unfold forward
  rw [←a.again.inverse,reverse_cancel,b]

theorem Gate.low (g : Gate) (x : Tape) : (g.read x).a=x g.site := rfl

theorem recurrence (y : Bool) (i t : Nat) (v : Cells) :
    (forward y i t v).a=(!v.a) := by
  obtain ⟨a,b⟩ := inserted y i t v
  rw [forward,Gate.low,a.cycle.bit,←Gate.low (station y i) (insert y i t v),b]

theorem On.next (h : On y i t x) (k : Nat) :
    (station y i).read (rowAt x i (k+1))=
      ForwardCarry.forward y i t ((station y i).read (rowAt x i k)) := by
  rw [advance]
  exact (h.repeat k).forward

theorem On.recover (h : On y i t x) (k : Nat) :
    ForwardCarry.recover y i t ((station y i).read (rowAt x i k)) k=(station y i).read x := by
  induction k generalizing x with
  | zero => rw [rowAt,Nat.mul_zero,steps,ForwardCarry.recover]
  | succ k ih =>
    have r : rowAt x i (k+1)=rowAt (steps x (period i)) i k := by
      rw [rowAt,rowAt,Nat.mul_succ,Nat.add_comm,steps_add]
    rw [ForwardCarry.recover,r,ih h.again,h.forward,inverse_forward]

/-- A changed partner is retained at that physical site, without any
effect on the selected bit, even between visits. -/
theorem partner (x : Tape) (g : Gate) (t : Nat) :
    let z := steps (flipSite x (g.d+2)) t
    (g.read z).a=(g.read (steps x t)).a ∧ (g.read z).b=(!(g.read (steps x t)).b) := by
  have h : Difference (flipSite x (g.d+2)) x ⟨g.d+1⟩ :=
    ⟨earlier _ (show g.d+1<g.d+2 by omega),by simp [Gate.site,flipSite]⟩
  exact ⟨(h.time t).before _ (Nat.le_refl _),(h.time t).bit⟩

theorem On.partner (h : On y i (station y i).write x) (k : Nat) :
    let g := station y i
    let z := rowAt (flipSite x (g.d+2)) i k
    g.output (steps z (g.use-g.write))=(g.output z).toggle (rowAt x i k g.site) := by
  let g := station y i
  have a := h.copy (earlier x (show g.d<g.d+2 by omega))
  have u := congrArg (Pair.toggle (g.output (rowAt (flipSite x (g.d+2)) i k)))
    (ForwardCarry.partner x g (period i*k)).1
  exact (a.trigger k).1.trans u

end Rule30.ForwardCarry
