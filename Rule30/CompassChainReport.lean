import Rule30.CompassChain
import Rule30.CompassLabel

/-!
Two extra commands, sample then invert, select only the last
gate in any five-command chain. The same local detector applies
to every pair of truth tables. It can watch from time zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write.Chain

def flag : Program
  | 0 => sample
  | _ => invert

def finalGate := label flag 2

theorem select_final (a b r c d : Bool) (i : Nat) (lt : i+2<7) :
    Matches (program a b r c d) (i+1) flag 0 2 ↔ i=4 := by
  constructor
  · intro h
    have x := h 0 (by decide)
    have y := h 1 (by decide)
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with
      rfl|rfl|rfl|rfl|rfl
    · change set b = sample at x
      simp [set,sample] at x
    · change set c = invert at y
      simp [set,invert] at y
    · change set c = sample at x
      simp [set,sample] at x
    · change sample = invert at y
      simp [sample,invert] at y
    rfl
  rintro rfl j hj
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> rfl

theorem reports (w : Nat) (a b r c d : Bool) (t : Nat) :
    let x := source w a b r c d 2
    finalGate.fires (run x t) ↔ t=11489 ∧ run x 11489 296=true := by
  let p := program a b r c d
  have read := (short_active p w (by decide : 4<7)).observe.2.2.2.2.2.1
  change finalGate.fires (run (short p 7 w) t) ↔ t=11489 ∧ run (short p 7 w) 11489 296=true
  rw [finalGate,labeled,show 11489=2634*4+953 by decide,read]
  constructor
  · rintro ⟨i,lt,rfl,h,e⟩
    have hi := (select_final a b r c d i lt).mp e
    subst i
    exact ⟨rfl,h⟩
  rintro ⟨rfl,h⟩
  exact ⟨4,by decide,rfl,h,(select_final _ _ _ _ _ 4 (by decide)).mpr rfl⟩

theorem Valid.report {w : Nat} {g f : Gate} (h : Valid w g f) (a b r c d : Bool) (t : Nat) :
    finalGate.fires (run (source w a b r c d 2) t) ↔
    t=11489 ∧ (f (g a b ^^ r) c ^^ d)=true := by
  have z := reports w a b r c d t
  dsimp only at z
  rw [z,(h.measured a b r c d 2).2.2.2.2.2.1]

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write.Chain
