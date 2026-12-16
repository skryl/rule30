import Rule30.DoubleTapePentRadixTripleStreamLoop

/-! The final bit crosses two real deletion rounds before acting as
the next head. In particular an intervention can enable or suppress
the following pair, with both later literals held fixed. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
open Hub (first)
open Pair (bits digits)
open Commands (Issued)

def cycle (x : Row) := run (run x period) period
def more (p : Schedule) (m : Nat) :=
  tail1 p.table (p.data m) (Station.deck p.operations (3*m+1))

structure Carry (x : Row) (p : Schedule) (m : Nat) (a b c : Bool) : Prop where
  station : Station.Ready x p.operations (3*m+1) (bits a b c)
  all : Scan x Tag.pop (Station.deck p.operations (3*m+2)) a b c
  second : Scan (run x period) Tag.pop (Station.deck p.operations (3*m+3)) b c false
  move : run x 66389 1460=c
  promote : run (run x period) 64348 2402=c
  first : Issued (run (cycle x) 60242) 4289 (link (link (more p (m+1)))) c
  enabled : Visit (cycle x) (bits c false false) p.table (p.data (m+1))
      (Station.deck p.operations (3*(m+1)+1))

variable {p : Schedule} {x : Row} {m : Nat} {a b c : Bool}

theorem carry (s : Station.Ready x p.operations (3*m+1) (bits a b c)) :
    Carry x p m a b c := by
  have q := s.advance
  rw [p.phase1] at q
  change Station.Ready _ _ _ (advance Tag.pop (bits a b c)) at q
  rw [Tag.erase] at q
  have t := q.advance
  rw [p.phase2] at t
  change Station.Ready _ _ _ (advance Tag.pop (bits b c false)) at t
  rw [Tag.erase,show 3*m+2+1=3*(m+1) by omega] at t
  have f := s.round
  have g := q.round
  have h := t.round
  rw [p.phase1] at f
  rw [p.phase2] at g
  rw [p.phase0] at h
  have r : Round x (bits a b c) Tag.pop (Station.deck p.operations (3*m+2)) := f
  have u : Round (run x period) (bits b c false) Tag.pop (Station.deck p.operations (3*m+3)) := g
  have v : Visit (cycle x) (bits c false false) p.table (p.data (m+1))
      (Station.deck p.operations (3*(m+1)+1)) := h
  have d := r.scan
  have e := u.scan
  have z := v.first.issue
  rw [(digits _ _ _).1,(digits _ _ _).2.1,(digits _ _ _).2.2] at d e
  rw [(digits _ _ _).1] at z
  refine ⟨s,d,e,?_,?_,z,v⟩
  · rw [r.outB.bit,emitB,(digits _ _ _).2.2]
    cases c <;> rfl
  rw [u.outA.bit,emitA,parity,(digits _ _ _).1,(digits _ _ _).2.1]
  cases b <;> cases c <;> rfl

theorem Carry.next (s : Carry x p m a b c) :
    let z := cycle x
    run z 63323 2863=p.u (m+1) ∧
    run z 64348 2402=(c && run z 63323 2863) ∧
    run z 65364 1921=p.v (m+1) ∧
    run z 66389 1460=(c && run z 65364 1921) ∧
    run z 68430 518=(c && p.test (m+1)) := by
  have t := s.enabled.pins
  rw [(digits _ _ _).1] at t
  dsimp only
  rw [t.2.1,t.2.2.2.1]
  exact ⟨rfl,t.2.2.1,rfl,t.2.2.2.2.1,t.2.2.2.2.2⟩

theorem Installed.carry (s : Installed x p) (m : Nat) :
    let z := orbit x (3*m)
    Carry (run z period) p m (run z 64348 2402) (run z 66389 1460) (run z 68430 518) := by
  have v := s.start m
  have h := v.pins
  dsimp only
  rw [h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2]
  exact Burst.carry (Station.Round.returns v)

theorem Installed.force (s : Installed x p) (m : Nat) (c : Bool) :
    let z := orbit x (3*m)
    Carry (run (putC z c) 1107) p m (p.live m && p.u m) (p.live m && p.v m) c := by
  have a := (s.start m).last c
  rw [(digits _ _ _).1] at a
  exact Burst.carry a

theorem Installed.intervene (s : Installed x p) (m : Nat) (h : p.live m=true) (a b : Bool) :
    let z := putAB (orbit x (3*m)) a b
    run z 2041 518=eval p.table a b ∧ Carry (run z 3148) p m a b (run z 2041 518) := by
  have t := (s.start m).gate (by rw [(digits _ _ _).1,h]) a b
  dsimp only
  rw [t.2.1]
  exact ⟨rfl,Burst.carry t.2.2⟩

theorem Installed.alter (s : Installed x p) (m : Nat) (a b : Bool) :
    let z := setUV (orbit x (3*m)) a b
    Carry (run z 4173) p m (p.live m && a) (p.live m && b) (p.live m && eval p.table a b) := by
  have t := (s.start m).inputs a b
  rw [(digits _ _ _).1] at t
  exact Burst.carry t.2.2.2

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
