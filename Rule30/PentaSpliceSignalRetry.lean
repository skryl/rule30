import Rule30.PentaSpliceSignalRestart
import Rule30.PentaSpliceChimeRepeat

/-! An arbitrary number of actual failed admissions, a genuine
success, and a second success after deleting the first generated
report. There are no further interventions. -/
namespace Rule30.Penta.Splice.Signal.Retry
open Chime Chime.Trials
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false
variable {n k : Nat}

def last (n : Nat) := 3*n+2

theorem period (n : Nat) : last n+1=(late n).r := rfl

theorem first (n : Nat) : (late n).Clear false (last n) := by
  intro j l
  cases e : (late n).ring false j
  · rfl
  exact False.elim ((Trials.actual n).1 (2*(last n)) (by unfold last;omega)
    (((late n).empty false (last n)).mpr ⟨j,l,e⟩))

theorem offer (l : k≤n) :
    let u := late n
    run (row u false) (195*(3*k+2)+13) (spot u (3*k+2)-4)=decide (k=n) := by
  have h : (late n).Clear false (3*k+2) := fun j q =>
    first n j (by unfold last;omega)
  have g := (trace h (by change 3*k+2<2*(3*n+3);omega)).2.2.1
  dsimp only
  rw [g]
  have w := equalPair n (3*k+2)
  have q : ((late n).tape.code (3*k+2)).1=true := by
    simp [late,tape,Trials.control,show (3*k+2)%3=2 by omega]
  have a := signal n (3*k+2)
  rw [←w] at a
  change Trials.test (pair (late n).tape false (3*k+2))=true ↔ _ at a
  rw [Trials.test,pair,q,Bool.true_and] at a
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,bit,a]
  omega

theorem restore (n : Nat) :
    update (late n) (last n) (some (Fork.changed (late n) false (last n)))=some false := by
  have q := (trace (first n) (by change last n<2*(3*n+3);unfold last;omega)).2.2.1
  have e := (offer (Nat.le_refl n)).symm.trans q
  rw [Fork.changed,←e,update]
  simp [mode,late,tape,Trials.control,last,show (3*n+2)%3=2 by omega,Trials.test,result]

theorem stop (n : Nat) : (live (late n) false (late n).r).isNone=true := by
  have e := (hit (late n) false (late n).r).mpr (Trials.actual n).2
  rw [e];rfl

theorem reset (n : Nat) :
    let u := late n
    let i := last n
    Fork.film u false i (195*i+13) (spot u i-4)=false ∧
    (∀j,j<u.r → Fork.film u false i (195*(u.r+j)) (spot u (u.r+j)+3)=false) ∧
    Fork.film u false i (195*(u.r+u.r)) (spot u (u.r+u.r)+3)=true := by
  dsimp only
  refine ⟨?_,?_,(Fork.again (first n) (period n) (restore n) _ (Nat.le_refl _)).mpr (Trials.actual n).2⟩
  · rw [Fork.first,last,offer (Nat.le_refl n)];simp
  intro j l
  exact Bool.eq_false_iff.mpr (fun v =>
    (Trials.actual n).1 _ (by change j<3*n+3 at l;omega)
      ((Fork.again (first n) (period n) (restore n) j (Nat.le_of_lt l)).mp v))

theorem retry (n : Nat) :
    let u := late n
    let i := last n
    Pin.Passage.Verdict (fun t => run (row u false) t 2) true (due u) ∧
    Pin.Passage.Verdict (Fork.movie u false i) true (due u) := by
  have a := record (late n) false
  have b := Fork.verdict (first n) (period n) (restore n)
  rw [(complete ..).mpr ⟨_,(Trials.actual n).2⟩] at a
  rw [stop] at b
  exact ⟨a,b⟩

end Rule30.Penta.Splice.Signal.Retry
