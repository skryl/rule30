import Rule30.DoubleTapePentRadixShiftLoop

/-! Both generated writes are read as command bits during deletion,
physically written one slot earlier, then read as the commands
selecting the head and the insertion position for the next pair. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
open Pair (bits digits)
open Commands (Issued)

def more (p : Schedule) (m : Nat) := tail1 (p.data m) (Station.deck p.operations (2*m+1))

structure Carry (x : Row) (p : Schedule) (m : Nat) (a b c : Bool) : Prop where
  station : Station.Ready x p.operations (2*m+1) (bits a b c)
  scan : Scan x Tag.pop (Station.deck p.operations (2*m+2)) a b c
  moveB : run x 64348 2402=b
  moveC : run x 66389 1460=c
  head : Issued (run (run x period) 60242) 4289 (link (link (more p (m+1)))) b
  flag : Issued (run (run x period) 61269) 3815 (link (more p (m+1))) c
  visit : Visit (run x period) (bits b c false) (p.data (m+1))
    (Station.deck p.operations (2*(m+1)+1))

variable {x : Row} {p : Schedule} {m : Nat} {a b c : Bool} {i : Data}

theorem carry (s : Station.Ready x p.operations (2*m+1) (bits a b c)) :
    Carry x p m a b c := by
  have q := s.advance
  rw [p.pop] at q
  change Station.Ready _ _ _ (advance Tag.pop (bits a b c)) at q
  rw [Tag.erase,show 2*m+1+1=2*(m+1) by omega] at q
  have f := s.round
  have g := q.round
  rw [p.pop] at f
  rw [p.issue] at g
  have r : Round x (bits a b c) Tag.pop (Station.deck p.operations (2*m+2)) := f
  have v : Visit (run x period) (bits b c false) (p.data (m+1))
      (Station.deck p.operations (2*(m+1)+1)) := g
  have d := r.scan
  have z := v.first.issue
  have w := v.second.issue
  rw [(digits _ _ _).1,(digits _ _ _).2.1,(digits _ _ _).2.2] at d
  rw [(digits _ _ _).1] at z
  rw [(Seven.rotated _).1,(digits _ _ _).2.1] at w
  refine ⟨s,d,?_,?_,z,w,v⟩
  · rw [r.outA.bit,emitA,parity,(digits _ _ _).1,(digits _ _ _).2.1]
    cases a <;> cases b <;> rfl
  rw [r.outB.bit,emitB,(digits _ _ _).2.2]
  cases c <;> rfl

theorem Carry.next (s : Carry x p m a b c) :
    let z := run x period
    let u := (p.data (m+1)).1
    let v := (p.data (m+1)).2
    run z 63323 2863=u ∧ run z 65364 1921=v ∧
    run z 64348 2402=(c || (b && u)) ∧
    run z 66389 1460=(b && if c then u else v) ∧
    run z 68430 518=(b && c && v) := by
  have t := s.visit.pins
  rw [(digits _ _ _).1,(digits _ _ _).2.1] at t
  exact ⟨t.2.2.1,t.2.2.2.2.1,t.2.2.2.1,t.2.2.2.2.2.1,t.2.2.2.2.2.2⟩

theorem Installed.carry (s : Installed x p i) (m : Nat) :
    let z := orbit x (2*m)
    Carry (run z period) p m (run z 64348 2402) (run z 66389 1460) (run z 68430 518) := by
  have v := s.visit m
  have t := v.pins
  dsimp only
  rw [t.2.2.2.1,t.2.2.2.2.2.1,t.2.2.2.2.2.2]
  exact Shift.carry (Station.Round.returns v)

theorem Installed.inputs (s : Installed x p i) (m : Nat) (u v : Bool) :
    let z := orbit x (2*m)
    let w := setUV z u v
    run (setU z u) 2041 1921=(p.data m).2 ∧
    Carry (run w 4173) p m (run (setU z u) 1025 2402) (run w 1025 1460) (run w 3066 518) := by
  have t := (s.visit m).inputs u v
  dsimp only at *
  rw [t.1,t.2.2.1,t.2.2.2.1]
  exact ⟨t.2.1,Shift.carry t.2.2.2.2⟩

theorem Installed.intervene (s : Installed x p i) (m : Nat) (l : p.current i m=(true,true))
    (b c : Bool) :
    let z := orbit x (2*m)
    run (putB z b) 2041 518=(p.data m).2 ∧ Carry (run (putBC z b c) 1107) p m true b c := by
  have h := s.visit m
  rw [l] at h
  have t := Visit.both (x:=orbit x (2*m)) (d:=p.data m)
    (y:=Station.deck p.operations (2*m+1)) h b c
  exact ⟨t.1,Shift.carry t.2⟩

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
