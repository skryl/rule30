import Rule30.ForwardBellVisit

/-!
The status at a qualified visit is always just the same site on
three successive ticks. The following receiver uses one contact
pair, a temporary scout and a timing walker. A return can launch
a new pair at the source. The controller is external and shared.
Nothing is written to the underlying Rule 30 orbit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Route
open Plan (Target)
open Pulse (Word)
open CTS (initial halted next Config)
open Duet (Slot)

abbrev Test := Trio.Bits → Prop

def verdict (p : Target) (test : Test) (c : Config p.prog) :=
  test (Trio.status (decide (c.phase=p.mark)) c.tape.head?)

def alarm (p : Target) (z : Nat) (r : Row) (test : Test) :=
  ∃ n i x, Visit p z r n i x ∧ test (Trio.line r (readAt i x))

variable {p : Target} {z n : Nat} {w : Word} {i : Slot p} {x : Lane}
  {test : Test} {c : Config p.prog}

theorem sound (g : alarm p z ((code p z).row w) test) :
    Halts next (verdict p test) (initial p.prog w) := by
  obtain ⟨n,i,x,h,k⟩ := g
  rw [h.status] at k
  exact ⟨n,k⟩

theorem complete (v : Visit p z ((code p z).row w) n i x)
    (h : Active (launch p z 0 w) z i x c)
    (g : Halts next (verdict p test) c) : alarm p z ((code p z).row w) test := by
  have f := installed p z w
  obtain ⟨m,k⟩ := g
  induction m generalizing n i x c with
  | zero =>
    refine ⟨n,i,x,v,?_⟩
    rw [readAt,←(sampled _ i x.pos).1]
    change test (status (film ((code p z).row w)) i x.pos)
    rw [h.seen f]
    exact k
  | succ m ih =>
    rw [iterateSource] at k
    by_cases e : halted c
    · rw [show next c=c by rw [next,e]] at k
      exact ih v h k
    obtain ⟨y,a,b⟩ := h.step f e
    exact ih (.next v a) b k

theorem correct (p : Target) (z : Nat) (w : Word) (test : Test) :
    alarm p z ((code p z).row w) test ↔ Halts next (verdict p test) (initial p.prog w) :=
  ⟨sound,complete .start (prepared p z w)⟩

theorem mark (p : Target) (z : Nat) (w : Word) :
    alarm p z ((code p z).row w) (fun v => Trio.marked v=true) ↔
      Halts next p.marked (initial p.prog w) := by
  rw [correct]
  apply exists_congr
  intro m
  rw [verdict,(Trio.decode ..).2,decide_eq_true_eq,Target.marked]

theorem ordinary (p : Target) (z : Nat) (w : Word) :
    alarm p z ((code p z).row w) (fun v => Trio.head v=none) ↔
      Halts next halted (initial p.prog w) := by
  rw [correct]
  apply exists_congr
  intro m
  rw [verdict,(Trio.decode ..).1,halted]
  simp

theorem packed (p : Target) (w : Word) :
    alarm p (program p) (input p w) (fun v => Trio.marked v=true) ↔
      Halts next p.marked (initial p.prog w) := mark p (program p) w

end Rule30.Rotor.Front.Pair.Compass.Bell.Route
