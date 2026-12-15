import Rule30.CompassBellCrestDriftPaint

/-!
The fixed residue transition table produces every padded slot
directly, including the zeros and gaps between generated ones.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform.Pattern
open Plan (Target Slot erase pack)
open Aligned (originPhase residue roots after)

variable {p : Target} (a : Pattern p)

def output : Node p → List (Node p)
  | some (z,true) =>
    paint p (roll p z.stop a.stride z.total) (scale p a.weight z.total)
      (scale p a.weight z.rank) (roll p z.stop a.stride z.rank)
      (pack p.width (p.prog.rules z.q))
  | _ => List.replicate p.width none

theorem width (z : Node p) : (a.output z).length=p.width := by
  rcases z with _|⟨x,_|_⟩
  · simp [output]
  · simp [output]
  rw [output,paintLen,Plan.pack_length (p.fits _)]

private theorem crossing (r n j q : p.Phase) (u : List Slot) (h : ¬p.sees q u=true) :
    paint p (roll p r a.stride n) (scale p a.weight n)
      (scale p a.weight j) (roll p r a.stride j) (p.scan q u).cells =
      (paint p r n j q u).flatMap a.output := by
  induction u generalizing q j with
  | nil => rfl
  | cons b u ih =>
    have empty (q : p.Phase) : Aligned.shift p q 0=q :=
      Aligned.still p q 0 (Nat.zero_mod _)
    cases b with
    | none =>
      simp only [Target.scan,paint,List.flatMap_cons,output,paintAppend,Plan.erase_pack,
        List.length_nil,List.count_nil,empty]
      rw [ih _ _ h]
      simp [pack,gaps]
    | some b =>
      rw [Target.sees,Bool.or_eq_true,not_or] at h
      simp only [Target.scan,paint,List.flatMap_cons,paintAppend,Plan.erase_pack]
      cases b with
      | false =>
        simp only [Target.emit,Bool.false_eq_true,if_false,List.length_nil,List.count_nil,
          empty,output]
        rw [ih _ _ h.2]
        simp [pack,gaps]
      | true =>
        have e : q≠p.mark := fun g => h.1 (by simp [g])
        have f : Aligned.shift p (scale p a.weight j) ((p.prog.rules q).count true)=
            scale p a.weight (p.inc j) := Uniform.step p _ _ _ _ (a.counts _ e)
        rw [show p.emit q true=p.prog.rules q by rfl,f,
          Uniform.step p _ _ _ _ (a.lengths _ e),ih _ _ h.2]
        rfl

theorem transfer (s : p.Frame) (h : ¬p.reports s) :
    tagged p (p.advance s)=(tagged p s).flatMap a.output := by
  have g := a.globals s h
  simp only [roots,population] at g
  have e := a.crossing (after p s) (residue p ((erase s.cells).count true)) (originPhase p)
    s.q s.cells h
  rw [zero,show scale p a.weight (originPhase p)=originPhase p from zero p _ _] at e
  rw [tagged,g.1,g.2]
  exact e

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform.Pattern
