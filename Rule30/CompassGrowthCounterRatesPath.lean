import Rule30.CompassGrowthCounterRates

/-!
A path certificate records every source instruction, its physical
test pin, and its effect on the bit. No tick on the path is skipped.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates

def keep : Pins := ⟨false,false⟩
def flip : Pins := ⟨true,false⟩
def passes (n : Nat) : List Pins := List.replicate n keep

inductive Path : State → List Pins → State → Prop where
  | done (s : State) : Path s [] s
  | tick {s d : State} {p : Pins} {ps : List Pins} (live : s.pc≠none)
      (read : p=⟨flag s,false⟩) (write : p.apply (label s)=label (next s))
      (rest : Path (next s) ps d) : Path s (p::ps) d

theorem split (s : State) (i j : Nat) :
    atTime s (i+j)=atTime (atTime s i) j := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add,atTime,iterateSource];exact ih (next s)

namespace Path
variable {s d : State} {ps : List Pins} (h : Path s ps d)
include h

theorem append {e : State} {qs : List Pins} (g : Path d qs e) : Path s (ps++qs) e := by
  induction h with
  | done => exact g
  | tick a r w _ ih => exact .tick a r w (ih g)

theorem result : eval ps (label s)=label d := by
  induction h with
  | done => rfl
  | tick _ _ w _ ih => rw [eval,w,ih]

theorem reaches : atTime s ps.length=d := by
  induction h with
  | done => rfl
  | tick _ _ _ _ ih => exact ih

theorem active {t : Nat} (l : t<ps.length) : (atTime s t).pc≠none := by
  induction h generalizing t with
  | done => simp at l
  | tick a _ _ _ ih =>
    cases t with
    | zero => exact a
    | succ t => exact ih (Nat.lt_of_succ_lt_succ l)

theorem project {z : Row} {n t : Nat} (a : Ready z n ps) (b : value z n ps=label s)
    (l : t≤ps.length) : run z t (point n ps-↑t)=label (atTime s t) := by
  induction h generalizing z t with
  | done =>
    have r : t=0 := by simpa using l
    rw [r,Int.natCast_zero,Int.sub_zero]
    exact b
  | @tick s d p ps _ _ w _ ih =>
    cases t with
    | zero => rw [Int.natCast_zero,Int.sub_zero];exact b
    | succ t =>
      have g := a.written
      rw [b,w] at g
      rw [Nat.add_comm t,run_add,shift,
        show point n ps+1-↑(1+t:Nat)=point n ps-↑t by omega]
      rw [Nat.add_comm 1]
      exact ih a.next g (Nat.le_of_succ_le_succ l)

theorem physical {z : Row} {n t : Nat} (a : Ready z n ps) (b : value z n ps=label s)
    (l : t<ps.length) :
    let v := run z t
    let j := point n ps-↑t
    let c := atTime s t
    v (j-2)=flag c ∧ v (j-1)=false ∧ v j=label c ∧ step v (j-1)=label (next c) := by
  induction h generalizing z t with
  | done => simp at l
  | @tick s d p ps _ r w _ ih =>
    cases t with
    | zero =>
      obtain ⟨u,f⟩ := a.pins
      have c := a.written
      rw [b,w] at c
      rw [r] at u f
      dsimp only
      rw [Int.natCast_zero,Int.sub_zero,shift,
        show point n ps+1-2=point n ps-1 by omega,Int.add_sub_cancel]
      exact ⟨u,f,by rw [←shift];exact b,c⟩
    | succ t =>
      have g := a.written
      rw [b,w] at g
      dsimp only
      rw [Nat.add_comm t,run_add,shift,
        show point n ps+1-↑(1+t:Nat)=point n ps-↑t by omega]
      have u := ih a.next g (Nat.lt_of_succ_lt_succ l)
      rw [Nat.add_comm 1]
      exact u

end Path
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
