import Rule30.DoubleTapePentRadixTripleCube

/-! Raw readings, issued commands, the checked station return and the
last bit's control over the subsequent productive transition. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Cube
open Pair (bits digits)
open Tag (rules Alarm Quiet)

structure Flow (x : Row) (h b c a d q : Bool) : Prop where
  first : Commands.Issued x 4289 (link (link rest)) h
  second : Commands.Issued (run x 1027) 3815 (link rest) b
  third : Commands.Issued (run x 2054) 3341 rest c
  writes : run x 4106 2402=a ∧ run x 6147 1460=d ∧ run x 8188 518=q
  station : Ready (run x 9295) rules 1 (bits a d q)
  carried : Tag.Carry (run x 9295) 0 a d q

variable {x : Row} {h b c a d q : Bool}

theorem Entry.flow (g : Entry x (bits h b c))
    (w : Commands.Issued x 4289 (link (link rest)) h) :
    Flow x h b c (h ^^ b) c ((h ^^ b) && !c) := by
  have u := (second g).issue
  have v := (third g).issue
  rw [(Seven.rotated _).1,(digits _ _ _).2.1] at u
  rw [(Seven.rotated _).2.1,(digits _ _ _).2.2] at v
  have p := (admission g).emit
  rw [←run_add] at p
  have r := p.next.emit
  rw [←run_add,←run_add] at r
  have t := r.next.emit
  rw [←run_add,←run_add] at t
  have s := t.finish
  rw [←run_add] at s
  have l : emitA Tag.issue.mix (bits h b c) false=(h ^^ b) := by
    rw [emitA,parity,(digits _ _ _).1,(digits _ _ _).2.1]
    cases h <;> cases b <;> rfl
  have m : emitB (bits h b c) Tag.issue.v=c := by
    rw [emitB,(digits _ _ _).2.2]
    cases c <;> rfl
  have z := t.bit
  rw [Tag.answers,l,m] at s z
  have y : Ready (run x 9295) rules 1 (bits (h ^^ b) c ((h ^^ b) && !c)) := s
  exact ⟨w,u,v,⟨p.bit.trans l,r.bit.trans m,z⟩,y,Tag.carry y⟩

theorem gate (h j k : Bool) :
    Flow (raw h j k) h k (j ^^ (!k)) (h ^^ k) (j ^^ (!k)) ((h ^^ k) && (j ^^ k)) := by
  have t := Entry.flow (h:=h) (b:=k) (c:=j ^^ (!k)) (start h j k) (head h j k)
  rwa [show (!(j ^^ (!k)))=(j ^^ k) by cases j <;> cases k <;> decide] at t

theorem live (g : Ready (run x 9295) rules 1 1) : Quiet x := by
  have z (r : Nat) : value rules 1 1 r≠4 := by
    have s := Tag.correct 0 (r+1)
    rw [Tag.onward] at s
    change value rules 1 1 r=_ at s
    rw [s,ne_eq,(Tag.fitsAll _ _).empty,Tag.empty]
    simp
  intro t
  have r := Station.Ready.shifted g (by decide) t
  have no : ¬∃k,t=9295+anchor k ∧ state (Station.maps (stream rules)) 1 1 k=4 := by
    rintro ⟨k,_,e⟩
    exact z k e
  exact ⟨fun u => no (r.1.mp u),fun u => no (r.2.mp u)⟩

theorem slow (r : Nat) : value rules 1 6 r=4 ↔ 2≤r := by
  cases r with
  | zero => decide
  | succ r =>
    have e := Tag.late 0 (r+1)
    rw [Tag.onward] at e ⊢
    exact e

def Outcome (x : Row) (a d : Bool) :=
  if d then Alarm x 149334 else if a then Quiet x else Alarm x 10260

theorem outcome (g : Flow x h b c a d (a && !d)) : Outcome x a d := by
  have r := g.station
  cases a <;> cases d
  · exact Tag.schedule (i:=4) (l:=0) r (by decide)
      (fun i => iff_of_true (Tag.stopped _ i) (Nat.zero_le i))
  · exact Tag.schedule (i:=6) (l:=2) r (by decide) slow
  · exact live r
  exact Tag.schedule (i:=2) (l:=2) r (by decide) (Tag.late 0)

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Cube
