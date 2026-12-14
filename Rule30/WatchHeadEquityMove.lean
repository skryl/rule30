import Rule30.WatchHeadEquity

/-!
The same representation is valid immediately after either choice.
A positive step lasts 46 ticks. An equality step lasts 3818 ticks,
leaving one or two 46-tick waits before the next marker arrives.
-/
namespace Rule30.HeadEquity
open Quad.Glider
open Quad.Glider.Tally (Bank Pending Machine Done Program Stream deck tail)
open Ruler (frame origin add)

def Low (x : Row) (s : State) (p : Tape) :=
  Pending x (edge s.r) s.gap (cards p s.r)

variable {x : Row} {j : Int} {p : Tape} {z : Stream} {s : State}
variable {n r u t a : Nat}

theorem remaining (h : Done x j t false z) (b : Bank x j a z)
    (l : a%23=0) (e : t=u+46*n) (phase : (a+u)%46=0) :
    Pending (frame x u) j n z := by
  have k := b.wait l (t:=u) (fun i hi => h.quiet i (by omega))
  refine ⟨k.align (by omega),?_,?_⟩
  · intro i hi
    rw [←add]
    change Packet.Has _ _ _ (Tally.clock i)
    rw [Tally.clock_eq (s:=u+i) (by omega)]
    exact h.quiet _ (by omega)
  rw [←add,←e]
  exact h.ready.mark

theorem first (p : Tape) (r : Nat) :
    cards p r 0=.probe (p r).1 (p r).2 ∧ cards p r 1=.gain := ⟨rfl,rfl⟩

theorem amount (p : Tape) (r : Nat) :
    Tally.elapsed (tail (program p) r) 1=3818+46*gain (p r) := by
  rw [Tally.elapsed,Tally.elapsed,Nat.zero_add]
  change Tally.Op.ticks (.sense (p r).1 (p r).2)=_
  unfold gain
  cases (p r).1 <;> cases (p r).2 <;> decide

theorem later (p : Tape) (r : Nat) :
    Tally.rest (cards p r) 2=cards p (r+1) := by
  rw [cards,show 2=2*1 by decide,Tally.deck_rest,Tally.tail_add]
  rfl

theorem depart (h : Machine x (edge r) false (cards p r)) :
    Pending (frame x 3818) (edge (r+1)) (gain (p r)) (cards p (r+1)) := by
  have g := h.run 1
  have b := h.bank.skipOp (p:=tail (program p) r) 1
  rw [Tally.tail_add,show edge r-5048*↑(1:Nat)=edge (r+1) by unfold edge;omega] at g b
  exact remaining g b (by decide) (amount _ _) (by decide)

theorem Low.advance (h : Low x s p) (a : s.Valid n) :
    Low (frame x s.cost) (s.next p) p := by
  by_cases e : s.u=s.v
  · have z : Pending x (edge s.r) 0 (cards p s.r) := by
      rw [←show s.gap=0 by unfold State.gap;omega]
      exact h
    have m := z.ready
    rw [Nat.mul_zero,origin] at m
    obtain ⟨_,_,r,u,_⟩ := State.equal p e
    rw [Low,State.cost,if_pos e,r,u]
    exact depart m
  have t : Pending x (edge s.r) s.gap (cards p s.r) := h
  obtain ⟨_,_,r,u,_⟩ := a.positive p e
  rw [Low,State.cost,if_neg e,r,u]
  exact t.skip (i:=1) (by have := a.order;unfold State.gap;omega)

theorem Low.test (h : Low x s p) (a : s.Valid n) :
    frame x 2 (edge s.r-3)=s.zero ∧ frame x 2 (edge s.r-2)=true := by
  have t : Pending x (edge s.r) s.gap (cards p s.r) := h
  have u := t.zero (first _ _).1
  have eq : (s.gap==0)=s.zero := by
    rw [State.zero,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_iff]
    have := a.order
    unfold State.gap;omega
  rwa [eq] at u

end Rule30.HeadEquity
