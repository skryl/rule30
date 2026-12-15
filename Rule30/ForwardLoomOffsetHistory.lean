import Rule30.ForwardLoomOffsetLanguage

/-! A common calibrated contact followed by exposed physical
registers on every prefix of either independent operand. -/
namespace Rule30.SparseTag.Offset
open ForwardLoom.Balance (Station footer Pulse)
open ForwardLoom.Select (header)
open ForwardLoom.Offset (word)
open ForwardLoom.Weave (Script)

def part (u : Bits) := header++ForwardLoom.Balance.scan u

variable (d m n : Nat) (b : Bool)

theorem history (u v : Bits) (h : pair m n=u++v) :
    let s := station d m n
    let z := sampled d m n b
    Pulse (run (start d m n b) s.ticks)
      (ForwardLoom.Scale.start s.tape) (s.sectionOf (part u))
      (s.reach (part u) z) (ForwardLoom.Weave.value (ForwardLoom.Balance.scan u) z) := by
  let s := station d m n
  have a : s.work=part u++(ForwardLoom.Balance.scan v++footer (u++v)) := by
    change word (pair m n)=_
    rw [h]
    simp [word,part,ForwardLoom.Balance.scan,List.flatMap_append,List.append_assoc]
  exact s.history (entry d m n b) _ _ a

theorem registerAt (u : Bits) :
    let z := sampled d m n b
    let p := ForwardLoom.Weave.value (ForwardLoom.Balance.scan u) z
    (ForwardLoom.Weave.score (part u) z:Int)-2*↑u.length=
      2*ForwardLoom.Balance.signed p
        (Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect.rank (Select.row u z)) := by
  have a := ForwardLoom.Offset.tally u (sampled d m n b)
  rw [word,ForwardLoom.Balance.add,ForwardLoom.Balance.add,
    ForwardLoom.Balance.emptyFooter,Nat.add_zero] at a
  dsimp only
  rw [part,ForwardLoom.Balance.add]
  exact a

end Rule30.SparseTag.Offset
