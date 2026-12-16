import Rule30.ForwardLoomSpindleChain

/-! Transfer both detector equivalences through the initial
loading and the entire memory program. This includes vertical
windows straddling either transition. -/
namespace Rule30.ForwardLoom.Spindle.Chain
open HiddenTile.Holly.Home.Nine (found detector)
open Bobbin (stride)
open Pins (Ready delay)

def time (m : Nat) := delay+stride*m
def ring (m : Nat) (a b : Bool) (t : Nat) := ∃v,t=time m+v ∧ Nand.hit a b v

variable {x : Row} {f : Schedule} {m t : Nat} {s : Slots} {a b : Bool}

theorem begin (g : Ready x (control f m) s) :
    Loaded (run x delay) f m s := g.arrival

theorem enter (g : Ready x (control f m) s) (e : eval f s m=Nand.pending a b) :
    Nand.Loaded (run x (time m)) a b := by
  rw [time,run_add]
  exact (begin g).consumer e

theorem foundAt (x : Row) (t v : Nat) : found x (t+v) ↔ found (run x t) v := by
  simp only [found,←run_add,Nat.add_assoc]

theorem before (g : Ready x (control f m) s) (h : Quiet f m) (l : t<time m) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  by_cases q : t<delay
  · exact g.early q
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
  rw [foundAt,run_add]
  exact (begin g).early h (by unfold time at l;omega)

theorem alarm (g : Ready x (control f m) s) (h : Quiet f m) (e : eval f s m=Nand.pending a b)
    (t : Nat) : (found x t ↔ ring m a b t) ∧
      (detector.fires (run x t) ↔ ring m a b t) := by
  by_cases q : t<time m
  · have r : ¬ring m a b t := by rintro ⟨v,w,_⟩;omega
    exact ⟨iff_of_false (before g h q).1 r,iff_of_false (before g h q).2 r⟩
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
  have u := (enter g e).alarm v
  rw [foundAt,run_add,u.1,u.2,ring]
  simp

theorem first (g : Ready x (control f m) s) (h : Quiet f m) (e : eval f s m=Nand.pending a b)
    (u : (!(a && b))=true) : Retry.First x (time m+Nand.stamp a b) := by
  have r := (enter g e).first u
  refine ⟨(foundAt _ _ _).mpr r.1,by rw [run_add];exact r.2.1,fun t l => ?_⟩
  by_cases q : t<time m
  · exact before g h q
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
  rw [foundAt,run_add]
  exact r.2.2 _ (by omega)

theorem never (g : Ready x (control f m) s) (h : Quiet f m)
    (e : eval f s m=Nand.pending true true) (t : Nat) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  by_cases q : t<time m
  · exact before g h q
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt q)
  rw [foundAt,run_add]
  exact (enter g e).never _

end Rule30.ForwardLoom.Spindle.Chain
