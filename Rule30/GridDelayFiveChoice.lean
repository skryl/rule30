import Rule30.GridDelayFiveLimits

/-!
A single previously written cell controls the destination. Its
original polarity needs no calibration. The same bit and then its
complement drive the immediate western neighbor. The gates occur on
the orbit. Independent single-site changes are checked separately.
-/
namespace Rule30.Grid.DelayWord.Five
open Ruler (frame)

theorem mid_epoch (j m : Nat) :
    frame (epoch (j+1) m) (period j)=epoch j (2*m+1) := by
  rw [epoch,epoch,period,←Ruler.add,Nat.pow_succ,←Nat.mul_assoc,
    Nat.mul_assoc (8*2^j) 2,Nat.mul_succ]

theorem double (x : Row) (j : Nat) :
    frame (frame x (period j)) (period j)=frame x (period (j+1)) := by
  rw [←Ruler.add,←Nat.mul_two,period,period,Nat.pow_succ,Nat.mul_assoc]

theorem neighboring {x : Row} {q : Int} (l : q< -2) (h : armed x q) :
    frame x 1 (q-1)=(x (q-1) ^^ x q) := by
  rw [show (1:Nat)=0+1 by rfl,HiddenTile.advance,Ruler.origin,
    show q-1+1=q by omega,show q-1+2=q+1 by omega,h.2 (q+1) (by omega) (by omega),
    localRule,Bool.or_false]

def pairUse (x : Row) (j : Nat) :=
  let q := tap (j+1)
  let i := tap j
  let y := frame x (period j)
  let z := frame y (period j)
  armed x q ∧ active y i ∧ wait y i (period j) ∧ armed z q ∧
    z q=(!x q) ∧ (active z q ↔ x q=false) ∧
    frame x 1 (q-1)=(x (q-1) ^^ x q) ∧ frame z 1 (q-1)=(z (q-1) ^^ !(x q))

/-- Only the cells strictly east of the selector are specified.
Every choice of the selector and the entire lower tape is allowed. -/
theorem independent (j m : Nat) (x : Row)
    (e : ∀ i>tap (j+1),x i=epoch (j+1) m i) : pairUse x j := by
  let q := tap (j+1)
  let u := epoch (j+1) m
  let z := frame x (period (j+1))
  have l : q< -2 := by have := (depth (j+1)).2;unfold q;omega
  have w : armed x q := (higher (by omega) e).mpr (live _ _)
  have g (t : Nat) (i : Int) (a : q<i) : frame x t i=frame u t i :=
    Ruler.same (a:=q+1) (fun _ b => e _ (by change q<_;omega)) _ _ (by omega)
  have a := g (period j)
  have b := g (period (j+1))
  unfold u at a b
  rw [mid_epoch] at a
  rw [next_epoch] at b
  have endgap : armed z q := (higher (by omega) b).mpr (live _ _)
  have r : q<tap j := rays.lower j
  have a0 (i : Int) (d : tap j<i) := a i (by omega)
  have l0 : tap j< -1 := by have := (depth j).2;omega
  have s : active (frame x (period j)) (tap j) :=
    ⟨(higher l0 a0).mpr (live _ _),l0,(a _ r).trans (fires j m).2.2⟩
  have t : z q=(!x q) := by
    unfold z q
    rw [Ladder.toggle e,next_epoch,source,source]
    by_cases a1 : m%2=0
    · rw [decide_eq_true (by omega),decide_eq_false (by omega)]
      cases x (tap (j+1)) <;> rfl
    rw [decide_eq_false (by omega),decide_eq_true (by omega)]
    cases x (tap (j+1)) <;> rfl
  have d : active z q ↔ x q=false := by
    rw [active,t,Bool.not_eq_true']
    exact ⟨fun h => h.2.2,fun h => ⟨endgap,by omega,h⟩⟩
  have c := neighboring l endgap
  rw [t] at c
  unfold pairUse
  dsimp only
  rw [double]
  exact ⟨w,s,revised l0 a0 (first_return _ _),endgap,t,d,neighboring l w,c⟩

theorem ordinary (j m : Nat) : pairUse (epoch (j+1) m) j :=
  independent _ _ _ (fun _ _ => rfl)

theorem diagnostic (j m : Nat) (d : Bool) :
    let x := replace (epoch (j+1) m) (tap (j+1)) d
    x (tap (j+1))=d ∧ pairUse x j := by
  refine ⟨by simp [replace],independent j m _ ?_⟩
  intro i l
  rw [replace,if_neg (by omega)]

theorem landed {j k m : Nat}
    (h : move (epoch j (2*m+1)) (tap j) (period j) (tap k)) :
    (k=j+1 ↔ epoch (j+1) m (tap (j+1))=false) ∧
    (k=j+1 ↔ epoch j (2*m+1) (tap (j+1))=polarity j) := by
  have d := (ordinary j m).2.2.2.2.2.1
  rw [mid_epoch] at d
  have f := selector j m
  dsimp only at f
  rw [←d,←f]
  have e : k=j+1 ↔ active (frame (epoch j (2*m+1)) (period j)) (tap (j+1)) :=
    ⟨fun a => by rw [←a];exact h.2.2,fun a => tap_inj (unique h.2.2 a)⟩
  exact ⟨e,e⟩

end Rule30.Grid.DelayWord.Five
