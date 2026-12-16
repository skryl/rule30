import Rule30.MovingReelSandStop

/-!
The western half of a live row is a code for all the remaining
requests. Compare rows at a contact itself. The code is independent
of the absolute date, the stored marker and the history of contacts.
-/
namespace Rule30.MovingReel.Sand
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race hiding State
open Rotor.Front.Pair.Compass.Queue.Flare (same)
open Cancel.Feedback hiding same
open Cascade (Low Ready gap layout reference pull splice)
open Spark (slots clock dates key done)

variable {x y z : Row} {n s t k : Nat} {u : Word} {a : Bool}

theorem back {r : Int} (h : ∀j>r,x j=y j) (e : run x k=run y k) : x=y := by
  induction k with
  | zero => exact e
  | succ k ih =>
    have q : run x k=run y k := by
      let b := r+↑k
      have g (i : Int) (w : b<i) : run x k i=run y k i :=
        light_cone (fun j f _=>h j (by unfold b at w;omega))
      have f (m : Nat) : ∀i>b-↑m,run x k i=run y k i := by
        induction m with
        | zero => simpa using g
        | succ m p =>
          intro i l
          have c := congrFun e (i+1)
          rw [run,run,Rule30.step,Rule30.step,show i+1-1=i by omega,p (i+1) (by omega),p (i+1+1) (by omega)] at c
          exact (by decide : ∀d e f g,localRule d f g=localRule e f g → d=e) _ _ _ _ c
      funext i
      exact f (b-i+1).toNat i (by omega)
    exact ih q

def field (s n : Nat) (u : Word) := layout 0 s (slots n u)
def code (u : Word) := field (clock 0) 0 u

theorem flow (l : s≤t) (d : t≤clock n) (u : Word) :
    run (field s n u) (t-s)=field t n u := by
  rw [field,field]
  rcases Spark.yet n u with r|⟨i,ns,r,g⟩
  · rw [r,layout,layout,←run_add,Nat.add_sub_of_le l]
  have v : t≤visit 0 (key i) := by
    change t≤clock i
    rw [(dates i).1]
    rw [(dates n).1] at d
    omega
  apply back (r:=5) (k:=gap 0 t (key i))
  · intro j w
    rw [Spark.ahead u (by omega)]
    have e : run (layout 0 s (slots n u)) (t-s) j=run (run ether s) (t-s) j := by
      apply light_cone
      intro c a _
      exact Spark.ahead u (by omega)
    rw [e,←run_add,Nat.add_sub_of_le l]
  rw [←run_add,show t-s+gap 0 t (key i)=gap 0 s (key i) by unfold gap finish;omega,
    r,layout,layout,(pull _ _ _).1,(pull _ _ _).1]
  funext j
  rw [splice,splice,Cascade.reference_end v,Cascade.reference_end (Nat.le_trans l v)]

theorem steady (n : Nat) (j : Int) : run ether (clock n) j=run ether (clock 0) j := by
  rw [periodic,periodic]
  apply same
  rw [(dates _).1,(dates _).1];omega

theorem periodicGap {s t m : Nat} (l : s+k=clock n) (p : t+k=clock m)
    (g : field (clock n) n u=field (clock m) m u) :
    field s n u=field t m u := by
  apply back (r:=5) (k:=k)
  · intro j w
    rw [field,field,Spark.ahead u (by omega),Spark.ahead u (by omega),periodic,periodic]
    apply same
    rw [(dates n).1] at l
    rw [(dates m).1] at p
    omega
  conv => lhs;rw [show k=clock n-s by omega,flow (by omega) (Nat.le_refl _)]
  conv => rhs;rw [show k=clock m-t by omega,flow (by omega) (Nat.le_refl _)]
  exact g

end Rule30.MovingReel.Sand
