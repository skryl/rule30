import Rule30.CompassGrowthCounterScaleRounds

/-!
Changing only the odd-X zero successor to HALT makes a stopping
variant. Establish the first correction across every instruction,
including all the intervening copies and successful tests.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
open Ruler (frame)
open Stop (odd)

def Clear (p : Place) (n : Nat) :=
  ∀ i<n, expect (visit p i)≠.copy true

theorem Clear.join {p : Place} {a b : Nat} (u : Clear p a) (v : Clear (visit p a) b) :
    Clear p (a+b) := by
  intro i h
  by_cases e : i<a
  · exact u i e
  rw [show i=a+(i-a) by omega,combine]
  exact v _ (by omega)

theorem outgoing (m : Nat) : Clear (entry m) (length m) := by
  intro i hi
  rw [transfer m i (by omega),expect,if_neg (by omega)]
  simp

theorem copying (m v : Nat) : Clear (.back m v) (v+1) := by
  induction v with
  | zero =>
    intro i h
    rw [show i=0 by omega]
    simp [visit,iterateSource,expect]
  | succ v ih =>
    intro i h
    cases i with
    | zero => simp [visit,iterateSource,expect]
    | succ i =>
      change expect (visit (next (.back m (v+1))) i)≠_
      rw [next,if_neg (by omega),Nat.add_sub_cancel]
      exact ih _ (by omega)

theorem second {m : Nat} (b : odd m=false) : Clear (test m) (span m) := by
  have e : visit (test m) 1=returnTo (grow m) (odd m) := by simp [visit,iterateSource,test,next]
  have f : Clear (test m) 1 := by
    intro i hi
    rw [show i=0 by omega]
    simp [visit,iterateSource,test,expect,b]
  have a : Clear (visit (test m) 1) (2*grow m+(odd m).toNat+1) := by
    rw [e,returnTo]
    exact copying _ _
  apply (f.join a).join
  rw [combine,e,returnTo,copy]
  exact outgoing _

theorem before (x y d : Nat) (h : ∀ j<d, odd (amount x y j)=false) :
    Clear (beginAt x y) (count x y d) := by
  induction d with
  | zero =>
    rw [count,beginAt]
    apply (copying _ _).join
    rw [copy]
    exact outgoing _
  | succ d ih =>
    rw [count]
    apply (ih (fun j hj => h j (by omega))).join
    rw [visits]
    exact second (h _ (by omega))

theorem continue_step {p : Place} (h : Valid p) (e : expect p≠.copy true) :
    Two.step (program true) (report p)=report (next p) := by
  cases p with
  | out m k =>
    by_cases a : k=length m
    · have b : odd m=false := by
        rw [expect,if_pos a] at e
        cases t : odd m <;> simp_all
      rw [report,a,final,next,if_pos rfl,b]
      simp [Two.step,program,returnTo,report,backward,grow,route,b]
    rw [next,if_neg a]
    exact push (by have := h.2;omega) _
  | back m v =>
    by_cases a : v=0
    · simp [a,next,report,entry,backward,forward,Two.step,program]
    rw [next,if_neg a]
    exact pull h.1 h.2 (by omega) _

theorem running (p : Place) (cut : Bool) : ¬Two.stopped (program cut) (report p) := by
  cases p <;> simp only [Two.stopped,report,forward,backward] <;>
    (repeat' split) <;> simp [program]

theorem agrees {x y k : Nat} (h : Clear (beginAt x y) k) :
    config true x y k=report (visit (beginAt x y) k) := by
  induction k with
  | zero => exact (installed x y).2.symm
  | succ k ih =>
    have a := ih (fun i l => h _ (by omega))
    have e := h k (Nat.lt_succ_self _)
    have g := (traces (installed x y).1 k).1
    have f : config true x y (k+1)=Two.step (program true) (config true x y k) :=
      Stop.successor ..
    rw [f,a,continue_step g e,successor]

def signal (x y k : Nat) :=
  let p := beginAt x y
  let z := frame (code.row (Growth.input x y)) (elapsed p k)
  watch z (visit p k).mass

theorem live_signal (x y k : Nat) : signal x y k=expect (visit (beginAt x y) k) :=
  (loop x y k).2.2.1

theorem first_cut (x y d : Nat) (h : ∀ j<d, odd (amount x y j)=false)
    (g : odd (amount x y d)=true) :
    let m := amount x y d
    let i := count x y d
    let p := beginAt x y
    let z := code.row (Growth.input x y)
    (∀ k≤i, read (frame z (elapsed p k)) (visit p k).mass=config true x y k ∧
      ¬Two.stopped (program true) (config true x y k)) ∧
    (∀ k<i, signal x y k≠.copy true) ∧ signal x y i=.copy true ∧
    config true x y i=⟨.oddX,0,3*m/2⟩ ∧
    config true x y (i+1)=⟨.stop,0,3*m/2⟩ ∧
    frame z (roundTime x y d+lag m) (aux m)=false := by
  have a := before x y d h
  have b : config true x y (count x y d)=⟨.oddX,0,3*amount x y d/2⟩ := by
    rw [agrees a,visits,test,report,final,g];rfl
  have c : 0<amount x y d := positive (Nat.succ_pos _) _
  dsimp only
  refine ⟨?_,fun k hk => by rw [live_signal];exact a _ hk,?_,b,?_,?_⟩
  · intro k hk
    have u : Clear (beginAt x y) k := fun i hi => a _ (by omega)
    rw [agrees u]
    have e := (scheduled (installed x y).1 k).2.2.2
    rw [prepare,seed,e]
    exact ⟨readout (traces (installed x y).1 k).1,running _ _⟩
  · rw [live_signal,visits,test,expect,if_pos rfl,g]
  · have f : config true x y (count x y d+1)=
        Two.step (program true) (config true x y (count x y d)) := Stop.successor ..
    rw [f,b];rfl
  rw [Ruler.add,(physical x y d).1,(decision c).2.2.2.2.1,g];rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
