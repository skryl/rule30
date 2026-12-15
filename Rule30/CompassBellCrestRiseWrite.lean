import Rule30.CompassBellCrestRiseInk

/-!
For an occupied high slot, compute all the child labels from the
parent with a signed division by two and a fixed finite table.
A zero or an empty slot contributes only gaps.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
open Pulse (Word)
open Plan (Target Slot erase pack)
open Aligned (after)

def output : Key → List Key
  | some ((q,r),true) =>
    ink (lane (scale r)) (scale r) (pack target.width (target.prog.rules q))
  | _ => List.replicate target.width none

theorem width (z : Key) : (output z).length=target.width := by
  rcases z with _|⟨⟨q,b⟩,_|_⟩
  · simp [output]
  · simp [output]
  rw [output,inkLength,Plan.pack_length (target.fits _)]

private theorem crossing (q : target.Phase) (r : Int) (u : List Slot)
    (b : ReadyWord q r (erase u)) (h : ¬target.sees q u=true) :
    ink (lane (scale r)) (scale r) (target.scan q u).cells =
      (ink q r u).flatMap output := by
  induction u generalizing q r with
  | nil => rfl
  | cons z u ih =>
    have empty (q : target.Phase) : Aligned.shift target q 0=q :=
      Aligned.still target q 0 (Nat.zero_mod _)
    have zero (q : target.Phase) : rank q []=0 := rfl
    cases z with
    | none =>
      simp only [Target.scan,ink,List.flatMap_cons,output,inkAppend,Plan.erase_pack,
        List.length_nil,zero,Int.add_zero,empty]
      rw [ih _ _ b h]
      simp [pack,gaps]
    | some z =>
      rw [Target.sees,Bool.or_eq_true,not_or] at h
      simp only [Target.scan,ink,List.flatMap_cons,inkAppend,Plan.erase_pack]
      change ReadyWord q r (z::erase u) at b
      cases z with
      | false =>
        simp only [Target.emit,Bool.false_eq_true,if_false,List.length_nil,zero,Int.add_zero,
          empty,output]
        rw [ih _ _ b h.2]
        simp [pack,gaps]
      | true =>
        have g : q≠target.mark := fun v => h.1 (by simp [v])
        rw [ReadyWord] at b
        have t := offset q r b.1 g
        rw [show target.emit q true=target.prog.rules q by rfl,t.1,t.2,ih _ _ b.2 h.2]
        rfl

theorem transfer {w : Word} {d : Nat} (h : Ready w (d+1)) :
    tagged (current w (d+1))=(tagged (current w d)).flatMap output := by
  obtain ⟨u,b,_⟩ := checkpoint (w:=w) (d:=d) (fun i l => h i (by omega))
  obtain ⟨v,g,_⟩ := checkpoint h
  have r : ReadyWord (current w d).q 0 (erase (current w d).cells) := by
    rw [b.1,b.2];exact starts _ _ _ rfl
  rw [tagged,g.1,show current w (d+1)=target.advance (current w d) from Aligned.more ..]
  exact crossing _ _ _ r (h d (by omega))

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Rise
