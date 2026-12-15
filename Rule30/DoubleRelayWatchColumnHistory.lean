import Rule30.DoubleRelayWatchColumnInput

/-!
Keep the earlier site-two samples on every edited orbit. A change
anywhere else preserves the two-tick window that straddles the edit.
-/
namespace Rule30.Two.Feedback.Five.Watch.Window
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare
open Recurrent

def sample (x : Row) (u : Nat) (j : Int) (s : Nat) :=
  if s<u then run x s 2 else run (toggle (run x u) j) (s-u) 2
def pairAt (x : Row) (u : Nat) (j : Int) (s : Nat) :=
  sample x u j s=false ∧ sample x u j (s+1)=false

structure History (x : Row) (u : Nat) (j : Int) (b : Bool) (d : Nat) : Prop where
  early : ∀ s<d,¬pairAt x u j s
  hit : pairAt x u j d ↔ b=true
  ever : (∃ s,pairAt x u j s) ↔ b=true

variable {x : Row} {u t d : Nat} {j : Int} {b r : Bool}

theorem prior (a : j≠2) {s : Nat} (e : s≤u) : sample x u j s=run x s 2 := by
  rcases Nat.eq_or_lt_of_le e with rfl|e
  · simp [sample,run,toggle,Ne.symm a]
  rw [sample,if_pos e]

theorem across (a : j≠2) {s : Nat} (e : s<u) :
    pairAt x u j s ↔ Column.pair x s := by
  rw [pairAt,prior a (by omega),prior a (by omega)];rfl

theorem future {s : Nat} (e : u≤s) :
    pairAt x u j s ↔ Column.pair (toggle (run x u) j) (s-u) := by
  simp only [pairAt,sample,Column.pair,if_neg (Nat.not_lt.mpr e),
    if_neg (show ¬s+1<u by omega),show s+1-u=s-u+1 by omega]

theorem splice (e : Report x b d) (p : u≤d) (a : j≠2)
    (f : Report (toggle (run x u) j) r (d-u)) : History x u j r d := by
  have before (s : Nat) (l : s<u) : ¬pairAt x u j s :=
    fun h => e.early s (by omega) ((across a l).mp h)
  have h (s : Nat) (z : pairAt x u j s) : r=true := by
    by_cases k : s<u
    · exact False.elim (before _ k z)
    exact f.hears.mp ⟨_,(future (by omega)).mp z⟩
  have hit (v : r=true) : pairAt x u j d := (future p).mpr (f.sound v).1.1
  refine ⟨?_,⟨h _,hit⟩,⟨fun ⟨_,l⟩ => h _ l,fun v => ⟨_,hit v⟩⟩⟩
  intro i hi
  by_cases k : i<u
  · exact before _ k
  exact fun z => f.early _ (by omega : i-u<d-u) ((future (by omega)).mp z)

theorem pinLarge (t : Nat) : 29≤pin t := by unfold pin Key.tap Key.address Rule30.Rotor.Front.Pair.Compass.Queue.Flare.gate;omega

theorem intervention (h : Key.Open (run x u) (index t) true) (p : u≤t) (g : Blank x) :
    History x u (pin t) (!run x u (pin t)) (u+lag t) := by
  have a := late g p h
  have e : Key.Open (run (toggle (run x u) (pin t)) 0) (index t) true := by
    apply Key.preserved h
    intro i l;rw [run,toggle,if_neg (by unfold pin;omega)]
  have q := late ((g.run u).edit (pin t)) (Nat.zero_le _) e
  rw [Nat.zero_add,run] at q
  have k : toggle (run x u) (pin t) (pin t)=(!run x u (pin t)) := if_pos rfl
  rw [k] at q
  exact splice a (by omega) (by have := pinLarge t;omega) (by rw [Nat.add_sub_cancel_left];exact q)

namespace Rig
variable {c : Rig}

theorem pinEdit (a y : Nat) (q : Bool) (fit : a<2^c.w) (ok : y+1≤c.capacity) :
    let x := c.input a y q
    History x (c.time (y+1)) (pin c.age)
      (!run x (c.time (y+1)) (pin c.age)) (c.date (y+1)) := by
  simp only [form]
  exact intervention (c.release a _ _ fit).1 (by unfold time age;omega) (c.boardBlank ..)

end Rig
end Rule30.Two.Feedback.Five.Watch.Window
