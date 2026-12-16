import Rule30.PentaSpliceSignalAfter

/-! With two complete traversals available after the edit, the
stationary detector decides eventual empty tape of that exact
continuation with no further qualifications. -/
namespace Rule30.Penta.Splice.Signal.Fork
open Chime
open CTS (Config halted)
set_option Elab.async false
variable {u : Source} {d c : Bool} {i j n : Nat}

def post (u : Source) (i : Nat) (c : Bool) :=
  u.cfg (2*(i+1)) (if u.test (mode u i,c) then [] else Bell.Tag.pair (result (mode u i) c))

theorem current (u : Source) (d : Bool) (i : Nat) (c : Bool) :
    event u d i c i=u.test (mode u i,c) := by
  rw [event,Edit.seen,if_pos rfl];rfl

theorem early (h : u.Clear d i) (l : j<i) (c : Bool) :
    event u d i c j=false := by
  rw [event,Edit.seen,if_neg (by omega),Edit.same (Nat.le_of_lt l)]
  exact h j l

theorem reg (u : Source) (d : Bool) (i : Nat) (c : Bool) (j : Nat) :
    Edit.reg u.tape d i c (i+1+j)=
      (rotate u (i+1)).tape.stateAt (result (mode u i) c) j := by
  induction j with
  | zero =>
    rw [Nat.add_zero,Edit.reg,if_pos rfl];rfl
  | succ j ih =>
    rw [←Nat.add_assoc,Edit.reg,if_neg (by omega),ih,Tape.stateAt]
    rfl

theorem eventAt (u : Source) (d : Bool) (i : Nat) (c : Bool) (j : Nat) :
    event u d i c (i+1+j)=(rotate u (i+1)).ring (result (mode u i) c) j := by
  rw [event,Edit.seen,if_neg (by omega),reg];rfl

theorem exact (h : u.Clear d i) (q : i+1+2*u.r≤n) (c : Bool) :
    (∃j,j<n ∧ event u d i c j=true) ↔ Halts CTS.next halted (post u i c) := by
  rw [post]
  by_cases g : u.test (mode u i,c)=true
  · rw [if_pos g]
    exact ⟨fun _ => ⟨0,rfl⟩,fun _ => ⟨i,by omega,(current ..).trans g⟩⟩
  rw [if_neg g,rotated]
  let v := rotate u (i+1)
  let a := result (mode u i) c
  constructor
  · rintro ⟨j,l,w⟩
    by_cases e : j<i
    · rw [early h e] at w;contradiction
    by_cases r : j=i
    · subst j;exact False.elim (g ((current ..).symm.trans w))
    obtain ⟨k,rfl⟩ : ∃k,j=i+1+k := ⟨j-(i+1),by omega⟩
    rw [eventAt] at w
    exact ⟨_,(v.empty a (k+1)).mpr ⟨k,by omega,w⟩⟩
  intro z
  obtain ⟨j,l,w⟩ := (v.empty a _).mp ((bounded v a).mp z)
  change j<2*u.r at l
  exact ⟨i+1+j,by omega,(eventAt ..).trans w⟩

end Rule30.Penta.Splice.Signal.Fork
