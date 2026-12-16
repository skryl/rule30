import Rule30.WatchHeadCanalTwinNorEdit

/-! On any run of permutations ending in 00, changing a generated
pair at any one round prevents every later report. The example
passes through 00 arbitrarily many times before the terminal test. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor
open Rule30.CyclicScan
open Twin (Bits Code)
open Meter.Thirteen
set_option Elab.async false

def Reversible (p : Code) := ∀i u v,p i u=p i v → u=v

variable {p : Code} {u v : Bits} {r k j : Nat}

theorem eval_add (p : Code) (z : Bits) (j k : Nat) :
    Twin.eval p 0 z (j+k)=Twin.eval p j (Twin.eval p 0 z j) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [←Nat.add_assoc,Twin.eval,Twin.eval,Nat.zero_add,ih]

theorem unique (a : Reversible p) (h : Twin.eval p r u k=Twin.eval p r v k) : u=v := by
  induction k with
  | zero => exact h
  | succ i ih =>
    rw [Twin.eval,Twin.eval] at h
    exact ih (a _ _ _ h)

theorem sensitive (a : Reversible p) (z w : Bits) (e : Row) (n : Nat) (g : j≤k)
    (s : Twin.eval p 0 z k=(false,false)) :
    let y := replay (install p z e k n) k n j w
    ((∃t,Cycle.alarm y t) ↔ w=Twin.eval p 0 z j) := by
  have r := (restart p z w e k n g).2.1
  have q (u : Bits) : accepts u=true ↔ u=(false,false) := by
    rcases u with ⟨b,c⟩;cases b <;> cases c <;> decide
  have l : Twin.eval p j (Twin.eval p 0 z j) (k-j)=(false,false) := by
    rw [←eval_add,show j+(k-j)=k by omega];exact s
  exact r.trans ((q _).trans ⟨fun h => unique a (h.trans l.symm),fun h => by rw [h];exact l⟩)

def cycle : Code := fun _ z => (!z.2,z.1 ^^ z.2)

theorem permutes : Reversible cycle := by
  intro i u v
  unfold cycle
  rcases u with ⟨a,b⟩;rcases v with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem repeats (z : Bits) (m : Nat) : Twin.eval cycle 0 z (3*m)=z := by
  induction m with
  | zero => rfl
  | succ i ih =>
    rw [show 3*(i+1)=3*i+1+1+1 by omega,Twin.eval,Twin.eval,Twin.eval,ih]
    rcases z with ⟨a,b⟩;cases a <;> cases b <;> rfl

theorem exampleRun (m n : Nat) (e : Row) :
    let k := 3*(m+1)
    let x := install cycle (false,false) e k n
    Shown (run x (duration (3*m+2))) (location k n (3*m+2)) (true,true) ∧
    Meter.Thirteen.Cycle.Miss (run x) (61230*(m+1)+1763+1677*n) ∧
    ∀j≤k,∀w,((∃t,Cycle.alarm (replay x k n j w) t) ↔ w=Twin.eval cycle 0 (false,false) j) := by
  let k := 3*(m+1)
  have a := result cycle (false,false) e k n
  have r := repeats (false,false) (m+1)
  have q := a.1 (3*m+2) (by unfold k;omega)
  rw [show 3*m+2=3*m+1+1 by omega,Twin.eval,Twin.eval,repeats] at q
  have u : accepts (Twin.eval cycle 0 (false,false) k)=true := by unfold k;rw [r];rfl
  have h := (a.2.1.2.1 u).2.2
  rw [show date k n+8=61230*(m+1)+1763+1677*n by unfold k date;omega] at h
  exact ⟨q,h,fun _ l w => sensitive permutes _ w e n l r⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinNor
