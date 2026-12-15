import Rule30.CompassGrowthCounterRaceReaderSparse

/-!
A decreasing source potential is used only in the proof. The
one-tick reader has no access to this measure. Its two terminal
labels certify arrival within 33 ticks or permanent silence.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
open Stop (detector)
open Timer (travel atZero)

def offset {p : Nat} : Label p → Nat
  | .check _ => 2
  | .first => 1
  | .down r => 3+r.val
  | .upX => 10
  | .reload => 2
  | .upY => 7
  | .stop => 0
  | .bonus => 0
  | .grow _ => 0

def rank {p : Nat} (c : State p) := 6*c.x+4*c.y+offset c.pc
def parked {p : Nat} (q : Label p) := q=.stop ∨ q=.bonus

variable {p : Nat} {c : State p} {z : Row}

theorem decrease (c : State p) (h : 0<offset c.pc) :
    rank (Two.step (program p) c)<rank c := by
  cases c with
  | mk q x y =>
    cases q with
    | check i =>
      by_cases u : x=0 <;> by_cases l : i.val=p <;>
        simp only [rank,Two.step,program,u,l,if_true,if_false,offset] <;> omega
    | down r =>
      by_cases u : y=0 <;> by_cases v : hit r=true <;> by_cases l : (r.val+1)%13=0 <;>
        simp only [rank,Two.step,program,u,v,l,Bool.false_eq_true,if_true,if_false,offset,advance] <;> omega
    | first | reload =>
      simp only [rank,Two.step,program,offset]
      split <;> simp only [offset,phase] <;> omega
    | upX | upY => simp only [rank,Two.step,program,offset,phase];omega
    | _ => simp [offset] at h

theorem live (a : At p c z) (h : ¬parked c.pc) : 0<offset c.pc := by
  cases a with
  | down => simp [drain];split <;> simp [offset] <;> omega
  | stop => exact False.elim (h (Or.inl rfl))
  | more => exact False.elim (h (Or.inr rfl))
  | _ => simp [test,extra,back,give,offset]

theorem decision (a : At p c z) (h : parked c.pc) :
    (c.pc=.stop ∧ Soon z) ∨ (c.pc=.bonus ∧ ¬detector.eventually z) := by
  rcases h with b|b
  · exact Or.inl ⟨b,soon a b⟩
  right
  refine ⟨b,?_⟩
  cases a with
  | more h => exact h
  | down => simp [drain] at b;split at b <;> contradiction
  | _ => cases b

theorem arrives (a : At p c z) :
    ∃ t≤286*rank c,∃ b : State p,parked b.pc ∧
      travel (sparse p) (atZero (bound:=289) c.pc) z t=atZero b.pc ∧ At p b (run z t) ∧
      ∀ j<t,¬detector.fires (run z j) := by
  generalize h : rank c=n
  induction n using Nat.strongRecOn generalizing c z with
  | ind n ih =>
    by_cases e : parked c.pc
    · exact ⟨0,Nat.zero_le _,c,e,rfl,a,fun _ h => False.elim (by omega)⟩
    have q : c.pc≠.bonus := fun b => e (Or.inr b)
    have f := instruction a (fun b => e (Or.inl b))
    rw [observed,if_neg q] at f
    obtain ⟨d,r,u,quiet⟩ := f
    rw [←small a] at r
    have l := bounded p c.pc (taps z)
    rw [←sparse,r] at l
    dsimp only at l
    have g := decrease c (live a e)
    obtain ⟨t,k,b,v,w,j,rest⟩ := ih _ (by omega) u rfl
    refine ⟨d+t,by omega,b,v,?_,by rw [run_add];exact j,?_⟩
    · rw [Timer.add,Timer.arrive r l.1 (by omega)]
      exact w
    intro i h
    by_cases q : i<d
    · exact quiet _ q
    rw [show i=d+(i-d) by omega,run_add]
    exact rest _ (by omega)

theorem finite (p x y : Nat) :
    let z := (code p plan).row (Growth.input x y)
    ∃ t≤289+286*(6*x+4*y+2),
      let u := travel (sparse p) (initial p) z t
      u.wait.val=0 ∧ (∀ j<t,¬detector.fires (run z j)) ∧
        ((u.pc=.stop ∧ Soon (run z t)) ∨ (u.pc=.bonus ∧ ¬detector.eventually (run z t))) := by
  let z := (code p plan).row (Growth.input x y)
  have a : At p (test p 0 x y) (run z 289) := by
    unfold z
    rw [encoded _ _ _ _ (planned p y)]
    exact At.check x y 0 (Nat.zero_le _) (Nat.zero_le _)
  obtain ⟨t,l,b,h,g,u,quiet⟩ := arrives a
  refine ⟨289+t,Nat.add_le_add_left l _,?_⟩
  have w : travel (sparse p) (initial p) z 289=atZero (test p 0 x y).pc := by
    rw [initial,Timer.quiet _ _ _ (Nat.le_refl 289) (Nat.le_refl 289)]
    rfl
  change _ ∧ _
  rw [Timer.add,w,g,run_add]
  refine ⟨rfl,?_,decision u h⟩
  intro i v
  by_cases q : i<289
  · rw [encoded _ _ _ _ (planned p y)]
    exact Cascade.safe _ (Nat.zero_le p) (Nat.zero_le x) (by unfold meet base;omega)
  rw [show i=289+(i-289) by omega,run_add]
  exact quiet _ (by omega)

theorem recognizes (p x y : Nat) :
    reads p ((code p plan).row (Growth.input x y)) ↔
      Halts (Two.step (program p)) (Two.stopped (program p)) (test p 0 x y) :=
  (four p x y).trans (Division.correct p x y).symm

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
