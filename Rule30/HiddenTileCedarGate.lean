import Rule30.HiddenTileCedarCheck

/-! Both raw launches occur before storage. The incoming selector
receives no continuation from the east. An occupied writer veto or
its child veto leaves the identical western continuation and zero. -/
namespace Rule30.HiddenTile.Cedar
open Pine (Common Stored process store)
open Mast (row checked_eq)
open Fir (Output)
open Reed (history)
open Restart (under)

def source (s : Bool) (y : Row) : Row := fun i =>
  if i< -4321 then under Pine.clock 0 4321 (Fir.tail 0 y) i else row (seed s) i

def Ready (x : Row) (s : Bool) (y : Row) :=
  ∀i,i<4340 → x i=source s y i

variable {x y : Row} {s : Bool} {d j n : Nat}

theorem stored (s : Bool) : Stored (run (row (seed s))) s := by
  have h := Mast.installed (seed s)
  have z := store h (accept s) (by cases s <;> decide)
  rw [Nat.sub_zero] at z
  exact ⟨Birch.trailing h (accept s),z⟩

theorem edited (h : Mast.veto (seed true) d j n=true) (l : d+n≤4320) :
    Stored (history (row (seed true)) d j) false := by
  simp only [Mast.veto,checked_eq,Bool.and_eq_true,bne_iff_ne] at h
  have v := ((Mast.installed (seed true)).traceRun h.1).2
  rw [Nat.zero_add] at v
  constructor
  · intro t
    rw [history]
    split
    · exact (stored true).1 t
    rename_i u
    have r := process (v.change j) h.2 (t-d)
    rwa [show d+(t-d)=t by omega] at r
  rw [history,if_neg (by omega)]
  exact store (v.change j) h.2 l

theorem Ready.agree (g : Ready x s y) (t : Nat) (i : Int)
    (l : -4321+↑t≤i) (u : i+↑t<4340) :
    run x t i=run (row (seed s)) t i := by
  apply light_cone
  intro j p q
  rw [g _ (by omega),source,if_neg (by omega)]

theorem dummy (y : Row) : Pine.Ready (Pine.source false false y) false false y :=
  fun _ _ => rfl

theorem Ready.lower (g : Ready x s y) (i : Int) (l : i< -4321) :
    x i=Pine.source false false y i := by
  rw [g _ (by omega),source,Pine.source,if_pos l,if_pos l]

theorem Ready.output (g : Ready x s y) : Output (run x 4323) s y :=
  Pine.establish (dummy _) (stored s).1 (stored s).2 g.agree g.lower
    (fun _ _ _ _ => rfl) (run_add _ 4320 1) (run_add _ 4321 2)

theorem Ready.edited (g : Ready x true y)
    (l : d≤4320) (e : Stored (history (row (seed true)) d j) false) :
    Output (history x d j 4323) false y := by
  apply Pine.establish (dummy _) e.1 e.2 _ _
    (fun t _ i s => Birch.editStep _ _ _ _ _ s)
    (Birch.editResume _ _ _ 4320 1 l) (Birch.editResume _ _ _ 4321 2 (by omega))
  · intro t i l h
    apply Birch.editCone
    intro k a b
    rw [g _ (by omega),source,if_neg (by omega)]
  intro i hi
  rw [history]
  split
  · exact g.lower i hi
  rw [show d=0 by omega,Nat.sub_self,run,Mast.altered,run,Mast.flip,if_neg (by omega)]
  exact g.lower i hi

theorem Ready.writer (g : Ready x true y) : Output (history x 0 738 4323) false y :=
  g.edited (by decide) (Cedar.edited vetoes.1 (by decide))

theorem Ready.child (g : Ready x true y) : Output (history x 98 831 4323) false y :=
  g.edited (by decide) (Cedar.edited vetoes.2 (by decide))

end Rule30.HiddenTile.Cedar
