import Rule30.CompassQueueFlareRunwayZeroSimulation

/-! Continuing the first calibration recognizes the same marked
commands as the second. It would give each remaining command an
extra factor 64^m in duration. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Zero
open Pulse (Word)
open Programs (layout)
open Focus.Path (state elapsed)

variable (b : Bool) (s : Tape) (m : Nat)

theorem tailState (i : Nat) :
    state (selected b).prog (input s m) (2*m+i)=state (selected b).prog (tape s) i := by
  have e : Queue.phase (selected b).prog (3*(2*m))=⟨0,(selected b).prog.positive⟩ := by
    apply Fin.ext
    change 3*(2*m)/3%(selected b).prog.size=0
    rw [show (selected b).prog.size=2 by cases b <;> rfl]
    omega
  rw [state,Focus.Path.plus,states b s m (Nat.le_refl _),atStep,Focus.cfg,e,Nat.sub_self,none]
  rfl

theorem tailReport (i : Nat) :
    let p := selected b
    let z := Fast.shape p.prog
    (early b s m).RawReport z p.mark.val (2*m+i) 0 ↔
      (host b s).RawReport z p.mark.val i 0 := by
  have a : (early b s m).E=launch 0 (input s m) := rfl
  have c := (geometry b s).2.2.2
  have h := (early b s m).rawMarkedStep (p:=selected b) (loaded b s m)
    ((early b s m).start a) (2*m+i)
  have g := (host b s).rawMarkedStep (p:=selected b) (hostLoaded b s)
    ((host b s).start c) i
  dsimp only
  rw [←h,←g]
  exact iff_of_eq (congrArg (selected b).marked (tailState b s m i))

theorem rate (i : Nat) :
    2*elapsed (selected b).prog (input s m) (2*m+i)=
      ticks (2*m)+64^m*(2*elapsed (selected b).prog (tape s) i) := by
  let p := (selected b).prog
  let v := state p (tape s) i
  have a := rebase m (tape s)
  have l : launch 0 (tape s)≤launch (3*i) v.tape := by
    have h := (Queue.range 0 (tape s)).2
    rw [Queue.limit,Nat.zero_add] at h
    have q : (tape s).length≤2 := by cases s <;> simp [tape]
    rcases Nat.lt_or_ge i 2 with e|e
    · have g : ∀ (b : Bool) (s : Tape), ∀ j : Fin 2,launch 0 (tape s)≤
          launch (3*j.val) (state (selected b).prog (tape s) j.val).tape := by
        intro b s
        cases b <;> cases s
        all_goals repeat' first | decide +kernel | rename_i bit;cases bit
      exact g b s ⟨i,e⟩
    have n := Nat.pow_le_pow_right (by decide : 0<2) (show 3*(tape s).length≤3*i by omega)
    rw [formula (3*i),Nat.mul_add,Nat.mul_one]
    omega
  have g : launch (3*(2*m+i)) v.tape=64^m*launch (3*i) v.tape := by
    rw [formula,formula,show 3*(2*m+i)=6*m+3*i by omega,Nat.pow_add,
      Nat.pow_mul 2 6,Nat.mul_assoc]
  rw [elapsed,elapsed,tailState]
  change 2*(launch (3*(2*m+i)) v.tape-launch 0 (prepend (2*m) (tape s)))=
    ticks (2*m)+64^m*(2*(launch (3*i) v.tape-launch 0 (tape s)))
  rw [g,Nat.mul_left_comm (64^m) 2,Nat.mul_sub (64^m)]
  have h := Nat.mul_le_mul_left (64^m) l
  unfold ticks
  omega

theorem differentDates :
    2*elapsed program (input branch 1) 5=453814 ∧
    ticks 2+stamp branch 3=7144 ∧
    ticks 2+date branch=27380 := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Zero
