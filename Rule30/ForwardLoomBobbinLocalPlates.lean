import Rule30.ForwardLoomBobbinLocalBlock

/-! The four Gear words and arbitrary banks of their pulse digits
satisfy the same bound on the time for any cut to settle. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Local
open Action (act below rep)
set_option Elab.async false

def phases (i : Index) := Neutral.route i 4

theorem maps (i : Index) :
    act (row i) (phases i)=phases (i+3) ∧ below (row i) (phases i)=row i := by
  have g (j : Index) : send (phi j) (row j)=⟨phi (j+3),row (j+1)⟩ :=
    (Gear.raw j).once
  simp only [phases,Neutral.route,Action.act,below,g]
  have f : ∀j : Index,j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases f i with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem size (i : Index) : (row i).length≤624 := by
  have g (n z : Nat) : (decode n z).length=n := by
    induction n generalizing z with
    | zero => rfl
    | succ n ih => rw [decode,List.length_cons,ih]
  have f : ∀j : Index,j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases f i with rfl|rfl|rfl|rfl <;> rw [row,g] <;> decide

theorem plateBlock (i : Index) : Block 624 (phases i) (phases (i+3)) (row i) :=
  block (carrier (maps i).2 (gearCheck i)) (maps i).1 (size i)

def lit (i : Index) (b : Bool) : Tape := if b then [[1,2,0,2][i.val]!] else []

theorem litImage (i : Index) (b : Bool) : children (lit i b)=slot i false b := by
  decide +revert

theorem pulseBlock (i : Index) (b : Bool) : Block 624 (phases i) (phases i) (lit i b) := by
  have g : below (lit i b) (phases i)=lit i b ∧ act (lit i b) (phases i)=phases i := by
    decide +revert +kernel
  have a : test (phases i)=true := by
    have c := plateBlock i
    have e := (show ∀j : Index,below [] (phases j)=[] by decide) i
    have z := c.base.fixed [] ⟨_,List.nil_append _⟩ e
    rw [Action.none] at z
    exact z
  have m : (lit i b).length≤1 := by
    cases b <;> first | exact Nat.zero_le _ | exact Nat.succ_le_succ (Nat.zero_le _)
  apply block _ g.2 (by omega)
  refine ⟨g.1,?_⟩
  rintro x h _
  have l := h.length_le
  have u : x=[] ∨ x=lit i b := by
    by_cases e : x.length=0
    · exact Or.inl (List.eq_nil_of_length_eq_zero e)
    exact Or.inr (h.eq_of_length_le (by omega))
  rcases u with rfl|rfl
  · rw [Action.none];exact a
  rw [g.2];exact a

theorem bankBlock (i : Index) (b : Bool) (n : Nat) :
    Block 624 (phases i) (phases i) (rep (lit i b) n) := by
  cases n with
  | zero => exact pulseBlock i false
  | succ n => exact (pulseBlock i b).copies n

theorem bankImage (i : Index) (b : Bool) (n : Nat) :
    children (rep (lit i b) n)=Counter.stock i false b n := by
  unfold Counter.stock
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,copies,children,List.flatMap_append,←children,←children,litImage,ih]

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Local
