import Rule30.QuickStopCadenceStep

/-! The external queue reader reverses each deletion from the next
tape and two literal signals. Its lookahead is bounded independently
of the run length. The oscillator detector makes no use of this reader. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence

open Triplet (Cfg Word)
variable {x : Row} {c : Cfg} {n : Nat}

theorem source (d : ¬CTS.halted c) :
    (CTS.next c).tape=c.tape.tail ++ if Triplet.writing c then [false,true] else [] := by
  unfold CTS.next Triplet.writing
  cases e : c.tape with
  | nil => exact False.elim (d e)
  | cons b w =>
    change (if b then w ++ (if c.phase.val=0 then [] else [false,true]) else w)=_
    have g : c.phase.val<2 := c.phase.isLt
    rcases show c.phase.val=0 ∨ c.phase.val=1 by omega with p|p <;>
      cases b <;> simp [p]

theorem recover (d : ¬CTS.halted c) :
    c.tape.headD false :: (if Triplet.writing c then
      (CTS.next c).tape.dropLast.dropLast else (CTS.next c).tape)=c.tape := by
  rw [source d]
  have u (w : Word) : (w++[false,true]).dropLast.dropLast=w := by
    rw [show w++[false,true]=(w++[false])++[true] by simp]
    simp
  cases h : c.tape with
  | nil => contradiction
  | cons b w => cases Triplet.writing c <;> simp [u]

theorem Rel.reconstruct (r : Rel n c x) : read n (port c x)=c.tape := by
  induction n generalizing c x with
  | zero =>
    rw [read]
    cases r with
    | done h p g =>
      rw [if_pos ((Rel.empty (.done (n:=0) h p g)).mpr h)]
      exact h.symm
    | loop p v =>
      have q := (v.read p).2
      rw [q.2,if_neg (by decide),q.1,pace v.1.primed,(transition p _).2.2.1]
      rfl
  | succ n ih =>
    rw [read]
    split
    next h => exact (r.empty.mp h).symm
    next h =>
      have d := mt r.empty.mpr h
      rw [arrive r.warm d]
      simp only [ih (r.drop d),(r.held d).1,r.write d]
      exact recover d

theorem Rel.update (r : Rel 9 c x) (d : ¬CTS.halted c) :
    tape (next (port c x))=(tape (port c x)).tail ++
      if append (port c x) then [false,true] else [] := by
  rw [arrive r.warm d,tape,tape,(r.step d).reconstruct,r.reconstruct,r.write d]
  exact source d

theorem Rel.arrive (r : Rel n c x) (d : ¬CTS.halted c) :
    head (port c x)=c.tape.headD false ∧ append (port c x)=Triplet.writing c ∧
    port c x 3=phase c ∧
    next (port c x)=port (CTS.next c) (run x 22) :=
  ⟨(r.held d).1,r.write d,pace r.warm c,Cadence.arrive r.warm d⟩

end Rule30.Quick.Stop.Free.Port.Cadence
