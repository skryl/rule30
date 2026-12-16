import Rule30.PentaPostOscillator

/-! The eastern installation can vary with the input over any
fixed finite region. A common bounded family of periods still
cannot accommodate every nonhalting compiled control. -/
namespace Rule30.Penta.Post.Rhythm
set_option Elab.async false

def index (cut : Nat) : Nat → Nat
  | 0 => cut
  | n+1 => width (index cut n)

theorem index_large (cut n : Nat) : cut≤index cut n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => exact Nat.le_trans ih (Nat.le_of_lt (large _))

theorem grows {a b : Nat} (e : a<b) (cut : Nat) : index cut a<index cut b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [index]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|l
    · exact large _
    exact Nat.lt_trans (ih l) (large _)

theorem decorated (i : Int) (T K L cut : Nat) (f : Nat → Row)
    (west : ∀a,∀z≤(0:Int),f a z=row a z)
    (east : ∀a b,∀z>i+↑L,f a z=f b z) :
    ∃y, cut≤y ∧ (¬Two.CM.Terminates Two.CM.example3 (control y)) ∧
      ¬Quiet (f y) i T K := by
  let rows (n : Nat) := f (index cut n)
  have separated (a b : Nat) (l : a<b) : rows a≠rows b := by
    have g : width (index cut a)<width (index cut b) :=
      grows (Nat.succ_lt_succ l) cut
    intro h
    have z := congrFun h (-↑(width (index cut a)))
    unfold rows at z
    rw [west _ _ (by omega),west _ _ (by omega)] at z
    exact (meeting ordinary g).1 z
  obtain ⟨n,_,h⟩ := budget rows i T K L (fun _ _ => east _ _) (fun a b l _ => separated a b l)
  exact ⟨index cut n,index_large cut n,live _,h⟩

theorem no_extension (i : Int) (T K L : Nat) (f : Nat → Row)
    (west : ∀a,∀z≤(0:Int),f a z=row a z)
    (east : ∀a b,∀z>i+↑L,f a z=f b z) :
    ¬∀a,(Quiet (f a) i T K ↔ ¬Two.CM.Terminates Two.CM.example3 (control a)) := by
  intro h
  obtain ⟨y,_,u,v⟩ := decorated i T K L 0 f west east
  exact v ((h y).mpr u)

end Rule30.Penta.Post.Rhythm
