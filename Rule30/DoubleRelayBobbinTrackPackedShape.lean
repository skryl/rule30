import Rule30.DoubleRelayBobbinTrackSymbols

/-! The first live letter keeps its lead flag when padded.
Shadows duplicate the next real letter and guards stay at the end. -/
namespace Rule30.DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {α : Type} {c : Controller α} {ex : Extra α} {l : Lane}
  {b : Bool} {w : List α} {t : List (Sym α)} {x y : α} {ys : List α}

private theorem leading (a : Packed b w t) : b=true → w≠[] := by
  induction a with
  | done | guard => simp
  | junk _ ih => exact ih
  | shadow | cell => simp

theorem Packed.active (a : Packed true w t) : w≠[] := leading a rfl

private theorem padded (j : Nat) (h : Packed b w t) :
    Packed b w (List.replicate j .junk++t) := by
  induction j with
  | zero => exact h
  | succ j ih => exact .junk ih

private theorem appendCells (u : List α) (h : Packed false w t) :
    Packed false (u++w) (u.map (Sym.cell false)++t) := by
  induction u with
  | nil => exact h
  | cons _ _ ih => exact .cell ih

theorem initial (h : w≠[]) : Packed true w (mark true w++[.last]) := by
  cases w with
  | nil => contradiction
  | cons x xs =>
    have z := appendCells xs (Packed.done (α:=α))
    rw [List.append_nil] at z
    exact .cell z

theorem pLast (c : Controller α) (ex : Extra α) (l : Lane) :
    Packed false [] (expand c ex l .last) :=
  .guard (padded (ex l .last) .done)

theorem pGuard (h : Packed false [] t) :
    Packed false [] (expand c ex l .guard++t) := by
  simp only [expand,parts,List.cons_append,List.append_assoc,List.nil_append]
  exact .guard (padded _ (.guard h))

theorem pJunk (h : Packed b w t) : Packed b w (expand c ex l .junk++t) :=
  padded (ex l .junk) h

theorem pCell (e : c.output (signal c l x) x=y::ys) (h : Packed false w t) :
    Packed b ((y::ys)++w) (expand c ex l (.cell b x)++t) := by
  simp only [expand,parts,e,List.cons_append,List.append_assoc,mark]
  exact .shadow (padded _ (.cell (appendCells _ h)))

theorem pShadow (e : c.output (signal c l x) x=y::ys) (h : Packed b ((y::ys)++w) t) :
    Packed b ((y::ys)++w) (expand c ex l (.shadow x)++t) := by
  simp only [expand,parts,e,List.cons_append,List.append_assoc,List.headD_cons,List.nil_append]
  exact .shadow (padded _ (.shadow h))

end Rule30.DoubleRelay.Bobbin.Track
