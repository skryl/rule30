import Rule30.Quad.GliderPair

/-!
Balancing a pair of successive target spellings fixes the total
width and time. The first target is d and its partner starts at ¬d.
The two command bits p and u are independent. The first target
selects both the time and location of the second command. -/
namespace Rule30.Quad.Glider.Transfer
open Packet Plan.Packed Ruler

structure Job where
  p : Bool
  d : Bool
  u : Bool
deriving DecidableEq

abbrev Program := Nat → Job

def block (a : Job) (r : Nat) :=
  join 1 (span (!a.d)) (stage a.u (!a.d) (r+phase a.d)) (stage a.p a.d r)

def Ready (x : Row) (j : Int) (a : Job) (r : Nat) :=
  Has x (j-1020) 1020 (block a r)

variable {x : Row} {j : Int} {a : Job} {r s : Nat} {q : Bool}

theorem block_eq (a : Job) (h : r%46=s%46) : block a r=block a s := by
  have eq : (r+phase a.d)%46=(s+phase a.d)%46 := by
    rw [Nat.add_mod r,Nat.add_mod s,h]
  rw [block,block,stage_eq _ _ h,stage_eq _ _ eq]

theorem split (h : Ready x j a r) :
    Has x (j-span a.d) (span a.d) (stage a.p a.d r) ∧
    Has x (j-1020) (span (!a.d)) (stage a.u (!a.d) (r+phase a.d)) := by
  have n := length a.d
  change Has x (j-1020) 1020 _ at h
  rw [show (1020:Nat)=span (!a.d)+span a.d by omega] at h
  obtain ⟨u,v⟩ := h.split
  rw [show j-1020+span (!a.d)=j-span a.d by omega] at v
  exact ⟨v,u⟩

theorem together (h : Has x (j-span a.d) (span a.d) (stage a.p a.d r))
    (k : Has x (j-1020) (span (!a.d)) (stage a.u (!a.d) (r+phase a.d))) :
    Ready x j a r := by
  have n := length a.d
  rw [show j-span a.d=j-1020+span (!a.d) by omega] at h
  have e := k.append h
  rw [show span (!a.d)+span a.d=1020 by omega] at e
  exact e

theorem Ready.edge (h : Ready x j a r) : Has x (j-1020) 2 (sync (r+63)) := by
  have y := Transfer.edge (split h).2
  rw [show phase (!a.d)+(r+phase a.d)=r+63 by have := pairPhase a.d;omega] at y
  exact y

theorem Ready.next (h : Ready x j a r) (k : Has x j 2 (sync r)) :
    Ready (frame x 1) j a (r+1) := by
  obtain ⟨u,v⟩ := split h
  apply together
  · apply stepStage u
    rwa [Int.sub_add_cancel]
  rw [show r+1+phase a.d=r+phase a.d+1 by omega]
  apply stepStage v
  rw [show j-1020+span (!a.d)=j-span a.d by have := length a.d;omega,Nat.add_comm r]
  exact Transfer.edge u

/-- The second operation remains ready, with its own phase,
throughout the first. -/
theorem Ready.pending (h : Ready x j a 0)
    (k : Clear x (j-span a.d) (phase a.d) (duration a.d))
    (t : Nat) (ht : t≤duration a.d) :
    Has (frame x t) (j-1020) (span (!a.d)) (stage a.u (!a.d) (phase a.d+t)) := by
  induction t with
  | zero =>
    rw [origin,Nat.add_zero,←Nat.zero_add (phase a.d)]
    exact (split h).2
  | succ t ih =>
    rw [add,←Nat.add_assoc]
    apply stepStage (ih (by omega))
    rw [show j-1020+span (!a.d)=j-span a.d by have := length a.d;omega]
    exact k t (by omega)

structure Pair (x : Row) (j : Int) (a : Job) (q : Bool) : Prop where
  first : Event x j q a.p a.d
  second : Event (frame x (duration a.d)) (j-span a.d) q a.u (!a.d)
  pending : ∀ t≤duration a.d,Has (frame x t) (j-1020) (span (!a.d))
    (stage a.u (!a.d) (phase a.d+t))

theorem Ready.process (h : Ready x j a 0) (k : Port x j q) :
    Pair x j a q ∧ Clear x (j-1020) 63 765 ∧ Port (frame x 765) (j-1020) q := by
  have n := length a.d
  have m := pairTime a.d
  obtain ⟨s,y,u⟩ := operate (split h).1 k
  have v := h.pending s (duration a.d) (Nat.le_refl _)
  rw [stage_eq (r:=phase a.d+duration a.d) (u:=0) _ _ (by rw [elapsed]),
    show j-1020=j-span a.d-span (!a.d) by omega] at v
  obtain ⟨t,z,w⟩ := operate v u
  rw [show j-span a.d-span (!a.d)=j-1020 by omega] at t w
  rw [←add,m] at w
  refine ⟨⟨y,z,h.pending s⟩,?_,w⟩
  intro i hi
  by_cases e : i<duration a.d
  · have r := Transfer.edge (h.pending s i (by omega))
    rw [show phase (!a.d)+(phase a.d+i)=63+i by have := pairPhase a.d;omega] at r
    exact r
  have rr := t (i-duration a.d) (by omega)
  rw [←add,show duration a.d+(i-duration a.d)=i by omega,
    sync_eq (u:=63+i) (by have := pairPhase a.d;have := elapsed a.d;omega)] at rr
  exact rr

end Rule30.Quad.Glider.Transfer
