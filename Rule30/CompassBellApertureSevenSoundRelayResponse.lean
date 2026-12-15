import Rule30.CompassBellApertureSevenSoundRelayWord

/-! The two sources of causal control are physically separated.
The generated Queue cell acts at tick 196. Every literal acts
later, regardless of the number of preceding controls. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.RelayGate.Fold
open SparseTag (Bits)
open Rotor.Front.Pair.Compass.Queue
open Tower.Sentry

def Result (y : Row) (t F : Nat) (a : Bool) :=
  (a=true →
    (∀i<F-t,face (run y i)=beat (t+i)) ∧ alarmBit.fires (run y (F-t)) ∧
    (∀i<F-t+98,¬Two.alarm.fires (run y i)) ∧ Two.alarm.fires (run y (F-t+98))) ∧
  (a=false → Landing.InPhase y t ∧ ¬alarmBit.eventually y ∧ ¬Two.alarm.eventually y)

variable {x : Row} {t n : Nat} {a : Bool}

theorem response (h : Shell.At x (endAt n) 0 a) (l : t≤endAt n) :
    Result (run x t) t (error n) a := by
  have d := (geometry n).2.2.2
  have u : t≤error n := by unfold error;unfold endAt at l;omega
  constructor
  · intro e
    subst a
    have f := Shell.broken h
    have g := Two.direct h
    rw [d] at f g
    refine ⟨fun i m => ?_,?_,fun i m => ?_,?_⟩
    · rw [←run_add];exact f.before _ (by omega)
    · rw [←run_add,Nat.add_sub_of_le u];exact f.first.1
    · rw [←run_add];exact g.earlier _ (by omega)
    rw [←run_add,←Nat.add_assoc,Nat.add_sub_of_le u];exact g.now
  intro e
  subst a
  have f := Shell.silent h
  refine ⟨fun i => ?_,?_,?_⟩
  · rw [←run_add];exact f _
  · rintro ⟨i,p⟩
    rw [←run_add] at p
    exact f.safe.1 ⟨_,p⟩
  rintro ⟨i,p⟩
  rw [←run_add] at p
  exact Bool.false_ne_true ((Two.output h).1.mp ⟨_,p⟩)

variable (v : Bits) (b c : Bool)

theorem main :
    let x := code.row (data v b c)
    (b=true ∧ (parity v ^^ c)=true → Break x (error v.length) ∧
      Two.Both x (error v.length+98)) ∧
    (¬(b=true ∧ (parity v ^^ c)=true) → Rings x ∧
      ¬Two.alarm.eventually x ∧ ¬alarmBit.eventually x) := by
  rw [layout]
  have h := ready v b c
  constructor
  · intro z
    rw [←(geometry _).2.2.2]
    rw [show (b && (parity v ^^ c))=true by rwa [Bool.and_eq_true]] at h
    exact ⟨Shell.broken h,Two.direct h⟩
  intro z
  rw [Bool.eq_false_iff.mpr (fun e => z ((iff_of_eq (Bool.and_eq_true _ _)).mp e))] at h
  have f := Shell.silent h
  exact ⟨f,fun p => Bool.false_ne_true ((Two.output h).1.mp p),f.safe.1⟩

theorem launch (u w : Bits) (a : Bool) :
    Result (run (code.row (input u w a b)) (letter u.length)) (letter u.length)
      (error (nbits u w)) (b && (parity u ^^ a ^^ parity w)) := by
  let d := (u++a::w).getLastD false
  let z := (u++a::w).dropLast
  have e : z++[d]=u++a::w := by
    rw [show z++[d]=_ from tail false (u++a::w),if_neg (by simp)]
  have p : z.length=nbits u w := by
    unfold z nbits
    rw [List.length_dropLast,List.length_append,List.length_cons];omega
  have g := ready z b d
  have f : (parity z ^^ d)=(parity u ^^ a ^^ parity w) := by
    have r := congrArg parity e
    rwa [join,show parity [d]=d by simp [parity],join,parity,←Bool.xor_assoc] at r
  rw [p,f] at g
  have m : input u w a b=data z b d := by rw [input,data,e]
  rw [m,layout]
  exact response g (by unfold letter endAt nbits;omega)

theorem toggled (u w : Bits) (a : Bool) :
    let x := code.row (input u w a b)
    let i := address (nbits u w) u.length
    let t := letter u.length
    Result (Recurrent.toggle (run x t) i) t (error (nbits u w))
      (b && !(parity u ^^ a ^^ parity w)) := by
  have g := launch b u w (!a)
  rw [one,show (parity u ^^ (!a) ^^ parity w)=(!(parity u ^^ a ^^ parity w)) by
    cases parity u <;> cases parity w <;> cases a <;> rfl] at g
  exact g

end Rule30.Watched.Control.Seven.Edge.Sound.RelayGate.Fold
