import Rule30.HiddenTilePineMast

/-! All incoming signals preserve the same low clock until
release, including after either of the diagnostic single edits. -/
namespace Rule30.HiddenTile.Pine
open Mast (pass trace checked_eq State West row)
open Reed (history)

def Common (v : Nat → Row) := ∀t,West (v t) (t%14)
def Stored (v : Nat → Row) (b : Bool) := Common v ∧ State b (v 4320) 8

variable {x : Row} {s b : Bool} {z t d j n : Nat}

theorem process (e : Mast.Exact x t z) (g : pass b t z n=true) (u : Nat) :
    West (run x u) ((t+u)%14) := by
  have a := e.accept g
  simp only [pass,checked_eq,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at g
  by_cases l : u≤n
  · have f : trace t z u≠0 := by
      intro h
      have v := g.1.1
      rw [←Nat.add_sub_of_le l,Mast.trace_add,if_pos h] at v
      contradiction
    exact (e.traceRun f).2.1
  have w := (a.2.after (u-n)).1
  have v := g.1.2
  rw [←run_add,show n+(u-n)=u by omega,show (u-n)%14=(t+u)%14 by omega] at w
  exact w

theorem store (e : Mast.Exact x t z) (g : pass b t z n=true) (l : t+n≤4320) :
    State b (run x (4320-t)) 8 := by
  have a := (e.accept g).2.after (4320-t-n)
  simp only [pass,checked_eq,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at g
  rw [←run_add,show n+(4320-t-n)=4320-t by omega,show (4320-t-n)%14=8 by omega] at a
  exact a

theorem stored (s b : Bool) : Stored (run (row (seed s b))) (s && b) := by
  have w := ordinary s b
  have h := Mast.installed (seed s b)
  have z := store h w (by cases s <;> cases b <;> decide)
  rw [Nat.sub_zero] at z
  exact ⟨Birch.trailing h w,z⟩

theorem edited (h : Mast.veto (seed s true) d j n=true) (l : d+n≤4320) :
    Stored (history (row (seed s true)) d j) false := by
  simp only [Mast.veto,checked_eq,Bool.and_eq_true,bne_iff_ne] at h
  have v := ((Mast.installed (seed s true)).traceRun h.1).2
  rw [Nat.zero_add] at v
  constructor
  · intro t
    rw [history]
    split
    · exact (stored s true).1 t
    rename_i u
    have r := process (v.change j) h.2 (t-d)
    rwa [show d+(t-d)=t by omega] at r
  rw [history,if_neg (by omega)]
  exact store (v.change j) h.2 l

theorem writer (s : Bool) :
    Stored (history (row (seed s true)) 6 72) false :=
  edited (edits s).1 (by decide)

theorem child (s : Bool) :
    Stored (history (row (seed s true)) 790 849) false :=
  edited (edits s).2 (by decide)

end Rule30.HiddenTile.Pine
