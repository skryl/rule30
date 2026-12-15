import Rule30.HiddenTileReedContrast
import Rule30.HiddenTileBirchGuard

/-! Every ordinary input and every later-head intervention has
the same pair stream below the active sites. This supplies the
boundary needed by the inverse in the initial installation. -/
namespace Rule30.HiddenTile.Birch
open Ruler (frame)

def field (t i : Nat) :=
  if t<4225 then Reed.west t i else Mast.west ((t-4225)%14) i

def Common (x : Nat → Row) :=
  ∀ t i,x t (-1-↑(i : Nat))=field t i

variable {x : Row} {a b : Bool} {t z d j n : Nat}

theorem headPart (g : Reed.trace a t z n≠0) (m : Nat) (l : m≤n) :
    Reed.trace a t z m≠0 := by
  intro f
  rw [←Nat.add_sub_of_le l,Reed.trace_add,if_pos f] at g
  contradiction

theorem trailing (e : Mast.Exact x 0 z) (g : Mast.pass b 0 z n=true) (u : Nat) :
    Mast.West (run x u) (u%14) := by
  have a := e.accept g
  simp only [Mast.pass,Mast.checked_eq,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at g
  by_cases l : u≤n
  · have f : Mast.trace 0 z u≠0 := by
      intro h
      have v := g.1.1
      rw [←Nat.add_sub_of_le l,Mast.trace_add,if_pos h] at v
      contradiction
    have w := (e.traceRun f).2.1
    simpa only [Nat.zero_add] using w
  have w := (a.2.after (u-n)).1
  have v := g.1.2
  rw [←run_add,show n+(u-n)=u by omega,show (u-n)%14=u%14 by omega] at w
  exact w

theorem follows (e : Reed.Exact x d z) (l : d≤4225) (h : Reed.pass a b d z n=true)
    (u i : Nat) : run x u (-1-↑i)=field (d+u) i := by
  simp only [Reed.pass,Reed.checked_eq,Bool.and_eq_true,bne_iff_ne] at h
  rw [field]
  split
  · rename_i v
    exact (e.traceRun (headPart h.1 u (by omega))).2.1 i
  rename_i v
  have f := (e.traceRun h.1).2
  rw [show d+(4225-d)=4225 by omega] at f
  have g := trailing ⟨f.1.restored,f.2⟩ h.2 (d+u-4225) i
  rw [←run_add,show 4225-d+(d+u-4225)=u by omega] at g
  exact g

theorem ordinary (a b : Bool) : Common (run (Reed.start a b)) := by
  intro u i
  simpa only [Nat.zero_add] using follows (Reed.installed _) (by decide)
    (Reed.checkedEntry a b) u i

theorem edited (l : d≤4225) (h : Reed.veto a z d j n=true)
    (c : Common (run (Reed.row z))) :
    Common (Reed.history (Reed.row z) d j) := by
  simp only [Reed.veto,Reed.checked_eq,Bool.and_eq_true,bne_iff_ne] at h
  have v := ((Reed.installed z).traceRun h.1).2
  rw [Nat.zero_add] at v
  intro t i
  rw [Reed.history]
  split
  · exact c t i
  rename_i u
  have r := follows (v.change j) l h.2 (t-d) i
  rwa [show d+(t-d)=t by omega] at r

def pair (c e : Bool) := c.toNat+2*e.toNat
def pulse (t : Nat) := pair (field t (4711-t)) (field t (4710-t))

theorem pairAt (w : Nat → Row) (h : Common w) (t : Nat) (l : t<4711) :
    Strip (w t) (-4712+↑t) 2 (pulse t) := by
  intro i hi
  rw [pulse]
  rcases show i=0 ∨ i=1 by omega with rfl|rfl
  · rw [show (-4712:Int)+↑t+↑(0:Nat)= -1-↑(4711-t:Nat) by omega,h]
    exact (show ∀ a b : Bool,a=(pair a b).testBit 0 by decide) _ _
  rw [show (-4712:Int)+↑t+↑(1:Nat)= -1-↑(4710-t:Nat) by omega,h]
  exact (show ∀ a b : Bool,b=(pair a b).testBit 1 by decide) _ _

end Rule30.HiddenTile.Birch
