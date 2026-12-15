import Rule30.HiddenTileIvyMeasure

/-! On the full trajectory any single writer or child veto
implements a genuine dropped appendant. The remaining queue
can be arbitrarily long at the time of the edit. -/
namespace Rule30.HiddenTile.Ivy.Count
open CTS (Program)
open Twig (Strike state reset)
open Willow (Slot)
open Fifo (revised)

variable {x : Row} {p : Program} {h : Nat → Nat} {k d j : Nat}

theorem revisedTape (s : Profile p h) (k u : Nat) :
    let i := updated (maps p) 0 3 k (k+1+u)
    allowed (h (k+1+u)) i ∧ tape (h (k+1+u)) i=revised p [true,true,true] k u := by
  dsimp only
  rw [updated.after,reset,constantFull,Nat.zero_add]
  have a := s.advance (s.missing k).1 u
  rw [(s.missing k).2,tape.full,←s.holds] at a
  exact a

theorem Loaded.replay (g : Loaded x p 3) (s : Profile p h) (v : Strike d j) (k u : Nat) :
    read h (veto x k d j) (k+1+u)=revised p [true,true,true] k u := by
  rw [read,Ready.changedPacket g (g.active _) v]
  exact (revisedTape s _ _).2

theorem Loaded.kept (g : Loaded x p 3) (s : Profile p h) (v : Strike d j) (k : Nat) :
    read h (veto x k d j) (k+1)=ones (h k+1) := by
  have a := g.replay s v k 0
  rw [revised,s.holds] at a
  exact a

theorem Loaded.stops (g : Loaded x p 3) (s : Profile p h) (v : Strike d j) (k t : Nat) :
    emptyAt (veto x k d j) 0 t ↔
      ∃u,t=anchor (k+1+u)+65 ∧ revised p [true,true,true] k u=[] := by
  rw [Ready.editedEmpty g (g.active k) v]
  constructor
  · rintro ⟨q,b,e⟩
    rcases Nat.lt_trichotomy q k with l|rfl|l
    · rw [updated,if_pos l,constantFull] at e
      exact False.elim ((by decide : (3:Slot)≠0) e)
    · rw [updated,if_neg (by omega),if_pos rfl,constantFull] at e
      exact False.elim ((by decide : (1:Slot)≠0) e)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤q by omega)
    obtain ⟨a,z⟩ := revisedTape s k u
    exact ⟨u,b,by rwa [←z,tape.empty a]⟩
  rintro ⟨u,b,e⟩
  obtain ⟨a,z⟩ := revisedTape s k u
  exact ⟨_,b,(tape.empty a).mp (z.trans e)⟩

end Rule30.HiddenTile.Ivy.Count
