import Rule30.CompassBellCrestPotentialInk

/-!
The invariant relates adjacent passes at each prefix, so a fixed
local substitution generates all padded cells at each live depth.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Law
open Plan (Target Slot erase pack)
open Aligned (after roots colours)

variable {p : Target} (a : Law p) (e : p.Phase)

def output : SlotKey p → List (SlotKey p)
  | some ((q,b),true) =>
    a.ink b (Aligned.shift p e (a.φ b).val) (pack p.width (p.prog.rules q))
  | _ => List.replicate p.width none

theorem width (z : SlotKey p) : (a.output e z).length=p.width := by
  rcases z with _|⟨⟨q,b⟩,_|_⟩
  · simp [output]
  · simp [output]
  rw [output,inkLength,Plan.pack_length (p.fits _)]

private theorem crossing (q r : p.Phase) (u : List Slot) (h : ¬p.sees q u=true) :
    a.ink r (Aligned.shift p e (a.φ r).val) (p.scan q u).cells =
      (a.ink q r u).flatMap (a.output e) := by
  induction u generalizing q r with
  | nil => rfl
  | cons b u ih =>
    have empty (q : p.Phase) : Aligned.shift p q 0=q :=
      Aligned.still p q 0 (Nat.zero_mod _)
    cases b with
    | none =>
      simp only [Target.scan,ink,List.flatMap_cons,output,inkAppend,Plan.erase_pack,
        List.length_nil,colours,show charge a.weight []=0 from rfl,empty]
      rw [ih _ _ h]
      simp [pack,gaps]
    | some b =>
      rw [Target.sees,Bool.or_eq_true,not_or] at h
      simp only [Target.scan,ink,List.flatMap_cons,inkAppend,Plan.erase_pack]
      cases b with
      | false =>
        simp only [Target.emit,Bool.false_eq_true,if_false,List.length_nil,colours,
          show charge a.weight []=0 from rfl,empty,output]
        rw [ih _ _ h.2]
        simp [pack,gaps]
      | true =>
        have g : q≠p.mark := fun v => h.1 (by simp [v])
        rw [show p.emit q true=p.prog.rules q by rfl,move,a.balance q g,
          same r (a.lengths q g),ih _ _ h.2]
        rfl

theorem endpoint (s : p.Frame) (u : a.Ready e s) (h : ¬p.reports s) :
    after p (p.advance s)=Aligned.shift p e (a.φ (after p s)).val := by
  rw [Aligned.sourcePhase p (p.advance s),Uniform.written,u]
  exact same _ (a.sum _ (mt (Aligned.reports p s).mpr h))

theorem transfer (s : p.Frame) (u : a.Ready e s) (h : ¬p.reports s) :
    a.tagged (p.advance s)=(a.tagged s).flatMap (a.output e) := by
  rw [tagged,a.endpoint e s u h]
  exact a.crossing e _ _ _ h

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential.Law
