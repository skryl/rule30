import Rule30.CompassBellApertureParse

/-!
Use a common delay depending only on input sizes. When the unary
parts have the same length, the live XOR reaches the station at
tick 70+10*j, where j is the candidate regenerated mark. Both
literal operands are free and the detector is armed at all times.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Physical

open Watched (alarm)
open Watched.Control (First)

/-- The common delay does not inspect either low symbol. -/
def margin (h m n : Nat) := launch h m n/6-(m+n)/2
def station (h : Nat) := code h (margin h)

private theorem multiple (h u : Nat) : delay h u%6=0 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [delay,Nat.pow_succ',Nat.mul_assoc];omega

theorem distance (h m : Nat) :
    30*depth (margin h m m) m+90=70+10*launch h m m := by
  have a := multiple h (2*(m+m)+1)
  unfold depth margin launch turns
  omega

theorem live (h m : Nat) (p q : Bool) :
    let j := launch h m m
    let x := (station h).row (tape h m m p q)
    run x (70+10*j) 2=(p ^^ q) ∧
    (run x (70+10*j) 2=true ↔ Mark (At (source h m m p q) j)) := by
  dsimp only [station]
  rw [installed,←distance]
  have r := (received (margin h m m) m p q).1
  rw [r]
  by_cases e : p=q
  · have a : ¬Reaches (source h m m p q) := by rw [verdict];simp [e]
    exact ⟨rfl,iff_of_false (by simp [e]) (fun b => a ⟨_,b⟩)⟩
  exact ⟨rfl,iff_of_true (by cases p <;> cases q <;> simp_all) (divergent h m m e).1⟩

theorem timed (h m : Nat) {p q : Bool} (b : p≠q) :
    let j := launch h m m
    FirstMark (source h m m p q) j ∧
      First ((station h).row (tape h m m p q)) (70+10*j+1) := by
  refine ⟨divergent h m m b,?_⟩
  have f := exact (margin h m m) m m p q
  simp only [Nat.lt_irrefl,if_false,if_neg b] at f
  rw [station,installed,←distance]
  exact f

theorem silent (h m : Nat) (p : Bool) :
    ¬Reaches (source h m m p p) ∧ ¬alarm.eventually ((station h).row (tape h m m p p)) := by
  have e : ¬Reaches (source h m m p p) := by rw [verdict];simp
  exact ⟨e,mt (encoded h (margin h) m m p p).mpr e⟩

/-- Six-command checkpoints see the actual bit on its way in. In
a separate trajectory, changing only that bit reverses the verdict. -/
theorem checkpoints (h m : Nat) (p q : Bool) (i : Nat) (a : 6*i+2<launch h m m) :
    let d := depth (margin h m m) m
    let x := (station h).row (tape h m m p q)
    let y := run x (60+60*i)
    let j := (4:Int)+↑(12*(d-2*i))
    y j=(p ^^ q) ∧ (alarm.eventually (Watched.flip y j) ↔ ¬alarm.eventually x) := by
  have e := distance h m
  let d := depth (margin h m m) m
  have b : 2*i<d := by unfold d;omega
  have r := decisive (margin h m m) m p q (2*i) (d-2*i-1) (by change d=_;omega)
  dsimp only [station]
  rw [installed]
  dsimp only at r
  rw [show 60+30*(2*i)=60+60*i by omega,
      show (16:Int)+↑(12*(d-2*i-1))=4+↑(12*(d-2*i)) by omega,
      Watched.Control.Twelve.phase,decide_eq_false (show (2*i)%2≠1 by omega),
      Bool.xor_false] at r
  exact r

end Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Physical
