import Rule30.PentaSpliceSignalFlip

/-! The modified tag run resumes on exactly the original table,
at the phase after the edited pair. For the proof a rotation
moves this phase to the beginning of the period. -/
namespace Rule30.Penta.Splice.Signal.Fork
open Chime
open CTS (Config halted)
set_option Elab.async false
variable {u : Source} {d c : Bool} {i k : Nat}

def rotate (u : Source) (i : Nat) : Source where
  tape := ⟨fun k => u.tape.code (i+k)⟩
  r := u.r
  loop := ⟨u.loop.1,by
    intro k _
    change u.tape.code (i+(k+u.r))=_
    rw [←Nat.add_assoc,u.loop.2 _ (Nat.zero_le _)]⟩
  test := u.test

theorem rules (u : Source) (i k : Nat) :
    u.program.rules ⟨(2*i+k)%u.program.size,Nat.mod_lt _ u.program.positive⟩=
    (rotate u i).program.rules ⟨k%(rotate u i).program.size,
      Nat.mod_lt _ (rotate u i).program.positive⟩ := by
  have g := u.rule (i+k/2) (k%2) (by omega)
  have q := (rotate u i).rule (k/2) (k%2) (by omega)
  rw [show 2*(i+k/2)+k%2=2*i+k by omega] at g
  rw [show 2*(k/2)+k%2=k by omega] at q
  exact g.trans q.symm

theorem rotated (u : Source) (i : Nat) (d : Bool) :
    Halts CTS.next halted (u.cfg (2*i) (Bell.Tag.pair d)) ↔
      Halts CTS.next halted ((rotate u i).start d) := by
  let v := rotate u i
  let x := u.cfg (2*i) (Bell.Tag.pair d)
  let y := v.start d
  have e (k : Nat) :
      ∃l w,iterateSource CTS.next x k=u.cfg (2*i+l) w ∧
        iterateSource CTS.next y k=v.cfg l w := by
    induction k with
    | zero =>
      refine ⟨0,_,rfl,?_⟩
      simp [iterateSource,y,Source.start,CTS.initial,Source.cfg]
    | succ k ih =>
      obtain ⟨l,w,g,q⟩ := ih
      have a (p : CTS.Program) (z : Config p) (j : Nat) :
          iterateSource CTS.next z (j+1)=CTS.next (iterateSource CTS.next z j) := by
        induction j generalizing z with
        | zero => rfl
        | succ j ih => exact ih (CTS.next z)
      rw [a,a,g,q]
      cases w with
      | nil =>
        exact ⟨l,[],rfl,rfl⟩
      | cons b w =>
        rw [u.tick,v.tick,rules,Nat.add_assoc]
        exact ⟨l+1,_,rfl,rfl⟩
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨l,w,a,b⟩ := e k
    exact ⟨k,by rw [b];rwa [a] at h⟩
  rintro ⟨k,h⟩
  obtain ⟨l,w,a,b⟩ := e k
  exact ⟨k,by rw [a];rwa [b] at h⟩

end Rule30.Penta.Splice.Signal.Fork
