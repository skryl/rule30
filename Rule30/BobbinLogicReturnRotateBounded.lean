import Rule30.BobbinLogicReturnRotateResult

/-! Unroll the controller table before starting the ordinary binary
source. The final test can erase both counters at once, at any size.
Only this bounded construction stores a depth parameter. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Rotate
open HiddenTile.Ivy.Fifo (Word line)
open Two (Instr)
set_option Elab.async false

variable {Q : Type} {p : Q → Instr Q} {s : Two.Config Q} {w : Word} {t : Nat}

def check : Instr Q → Tail.Program
  | .halt => blank
  | _ => live

def supply (p : Q → Instr Q) : Nat → Store Q
  | 0 => fun q => install (code .erase) fun _ => check (p q)
  | k+1 => stage p (supply p k)

private theorem keepAlive (e : read w t=board live 0 0) : ¬∃u,line source w u=[] := by
  rintro ⟨u,g⟩
  have h (n : Nat) : ∃j, n≤j ∧ read w j=⟨0,[0]⟩ := by
    induction n with
    | zero =>
      obtain ⟨j,_,r⟩ := turnsAt e 1
      exact ⟨j,Nat.zero_le _,r⟩
    | succ n ih =>
      obtain ⟨j,k,a⟩ := ih
      obtain ⟨r,v,c⟩ := strict a (by decide) (show 0<1 by decide)
      exact ⟨r,by omega,c⟩
  obtain ⟨j,k,a⟩ := h u
  have r := silent k g
  rw [a] at r
  contradiction

theorem finalTest (e : read w t=encode (supply p 0) s) :
    (∃u,line source w u=[]) ↔ Two.stopped p s := by
  have a := erase (v:=check (p s.pc)) s.x s.y
    (ready (code .erase) (fun _ => check (p s.pc))) w t e
  obtain ⟨u,_,r⟩ := a
  unfold Two.stopped
  cases k : p s.pc <;> rw [k] at r
  · exact iff_of_false (keepAlive r) (by simp)
  · exact iff_of_false (keepAlive r) (by simp)
  · exact iff_of_false (keepAlive r) (by simp)
  · exact iff_of_false (keepAlive r) (by simp)
  exact iff_of_true (empty (p:=3) r) rfl

theorem depth (k : Nat) (e : read w t=encode (supply p k) s) :
    (∃u,line source w u=[]) ↔ Two.stopped p (iterateSource (Two.step p) s k) := by
  induction k generalizing s t with
  | zero => exact finalTest e
  | succ k ih =>
    have g := built p (supply p k)
    by_cases a : Two.stopped p s
    · rw [Two.fixed a]
      exact iff_of_true (terminal g a e) a
    obtain ⟨j,_,r⟩ := advance g a w t e
    exact ih r

theorem bounded (p : Q → Instr Q) (s : Two.Config Q) (k : Nat) :
    (∃u,line source (tape (supply p k) s) u=[]) ↔
      Two.stopped p (iterateSource (Two.step p) s k) := depth k (installed _ _)

theorem boundedCM2 (p : Two.CM.Table) (s : Two.CM.State) (k : Nat) :
    (∃u,line source (tape (supply (Two.CM.program p) k) (Two.CM.start p s)) u=[]) ↔
      Two.CM.finished p (iterateSource (Two.CM.next p) s k) := by
  rw [bounded,Two.CM.run,(Two.CM.simulate p _).2]

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Rotate
