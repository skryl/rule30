import Rule30.WatchHeadCanalEarlier

/-!
Fit a western strip to a moving source ending at an inspection tick.
Only the two boundary values on each earlier tick are used. The
boundary value on the inspection tick is left to Rule 30.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch
open Packet

private def strip (a c : Bool) (y : Row) (r : Int) : Nat → Bool × Bool
  | 0 => (a,c)
  | k+1 =>
    let p := strip a c y r k
    (localRule (y (r-↑k)) p.1 p.2,p.1)

private def priorRow (a c : Bool) (y : Row) (r : Int) : Row :=
  fun i => (strip a c y r (r-i).toNat).1

/-- At the final inverse step splice in the entire original upper ray. -/
private def join (s : Row) (r : Int) (y : Row) : Row := fun i => if i≤r then y i else s i

private theorem priorStep (x y : Row) (r : Int) :
    Rule30.step (join x (r-1) (priorRow (x r) (x (r+1)) y r))=join (Rule30.step x) r y := by
  let a := x r
  let c := x (r+1)
  let z := join x (r-1) (priorRow a c y r)
  have low (k : Nat) : z (r-↑k)=(strip a c y r k).1 := by
    cases k with
    | zero => simp [z,join,strip,a];omega
    | succ k =>
      simp only [z,join,priorRow,if_pos (by omega : r-↑(k+1:Nat)≤r-1),
        show (r-(r-↑(k+1:Nat))).toNat=k+1 by omega]
  have high (k : Nat) : z (r-↑k+1)=(strip a c y r k).2 := by
    cases k with
    | zero => simp [z,join,strip,c];omega
    | succ k => rw [show r-↑(k+1:Nat)+1=r-↑k by omega,low];rfl
  funext i
  change Rule30.step z i=_
  by_cases h : i≤r
  · let k := (r-i).toNat
    have e := low (k+1)
    rw [strip,←low k,←high k,show r-↑k=i by unfold k;omega,
      show r-↑(k+1:Nat)=i-1 by unfold k;omega] at e
    rw [join,if_pos h,Rule30.step,e]
    simp [localRule]
  simp only [z,join,Rule30.step,if_neg (by omega : ¬i-1≤r-1),
    if_neg (by omega : ¬i≤r-1),if_neg (by omega : ¬i+1≤r-1),if_neg h]

def fit (x : Row) : Nat → Int → Row → Row
  | 0,r,y => join x r y
  | k+1,r,y => fit x k (r-1) (priorRow (run x k r) (run x k (r+1)) y r)

theorem fitted (x : Row) (t : Nat) (r : Int) (y : Row) :
    run (fit x t r y) t=join (run x t) r y ∧
    ∀ u≤t, ∀ i>r-↑t+↑u, run (fit x t r y) u i=run x u i := by
  induction t generalizing r y with
  | zero =>
    refine ⟨rfl,?_⟩
    intro u hu i hi
    rw [show u=0 by omega]
    exact if_neg (by omega : ¬i≤r)
  | succ k ih =>
    obtain ⟨p,q⟩ := ih (r-1) (priorRow (run x k r) (run x k (r+1)) y r)
    have e : run (fit x (k+1) r y) (k+1)=join (run x (k+1)) r y := by
      rw [fit,run,p,priorStep]
      rfl
    refine ⟨e,?_⟩
    intro u hu i hi
    by_cases h : u=k+1
    · rw [h,e,join,if_neg (by omega)]
    rw [fit]
    exact q _ (by omega) _ (by omega)

def mount (x : Row) (t n : Nat) : Row :=
  fit x t (origin t n+30) (lay (origin t n) 8 shell)

theorem mounted (x : Row) (t n : Nat) :
    Lower (run (mount x t n) t) (origin t n) 8 ∧
    Has (run (mount x t n) t) (origin t n+1) 30 shell ∧
    ∀ u≤t, ∀ i≥origin t n+31-↑t+↑u, run (mount x t n) u i=run x u i := by
  obtain ⟨p,q⟩ := fitted x t (origin t n+30) (lay (origin t n) 8 shell)
  refine ⟨?_,?_,fun u hu i h => q u hu i (by omega)⟩
  · intro i
    rw [mount,p,join,if_pos (by omega),lower]
  intro i hi
  rw [mount,p,join,if_pos (by omega),upper]

theorem mountedInput {x : Row} {t n : Nat} {v : Bool}
    (p : run x t (origin t n+31)=v)
    (q : ∀ i, origin t n+31<i → i≤origin t n+36 → run x t i=false) :
    Input (run (mount x t n) t) (origin t n) v := by
  obtain ⟨a,b,c⟩ := mounted x t n
  exact assemble a b ((c t (by omega) _ (by omega)).trans p)
    (fun i l u => (c _ (by omega) _ (by omega)).trans (q _ l u))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch
