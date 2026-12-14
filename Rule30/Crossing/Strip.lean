import Rule30.Crossing.Branch
import Rule30.Routing

/-!
A strip certificate may mix groups of three ticks with single ticks.
It protects the entire left exterior in addition to certifying a
finite output. This also lets us reconstruct a program independently
of all runtime decisions.
-/
namespace Rule30.PhaseReader.Memory.Route.Strip
open Packet Plan.Packed Routing

def elapsed : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 3 else 1) + elapsed bs

def check (w z : Nat) (n a : Nat) : List Bool → Bool
  | [] => decide (w ≤ n) && agree w a z
  | true::bs =>
    decide (6 ≤ n) &&
      check w z (n - loss ((a >>> (n-6)) &&& 63)) (evolve (a &&& ones n) 3) bs
  | false::bs => decide (2 ≤ n) && check w z (n-2) (evolve a 1) bs

def Same (x y : Row) (j : Int) := ∀ i < j, x i = y i

variable {x y : Row} {j : Int} {a n t w z : Nat}

private theorem prior (h : Same x y (j+n)) (lt : 2*t ≤ n) :
    Same (run x t) (run y t) (j+t) := by
  intro i hi
  apply light_cone
  intro k _ le
  exact h k (by omega)

private theorem match_next (h : Has x j n a) (q : Has y j n a)
    (p : Same x y j) : Same x y (j+n) := by
  intro i hi
  by_cases lt : i < j
  · exact p i lt
  have e := (h (i-j).toNat (by omega)).symm.trans (q _ (by omega))
  rwa [show j+↑(i-j).toNat=i by omega] at e

private theorem copy (h : Has x j n a) (e : Same x y (j+n)) :
    Has y j n a := fun i hi => (h i hi).trans (e _ (by omega))

theorem sound {bs : List Bool} (h : Has x j n a)
    (ok : check w z n a bs = true) :
    Has (front x (elapsed bs)) j w z ∧
    ∀ y, Same x y (j+n) → Same (front x (elapsed bs)) (front y (elapsed bs)) j := by
  induction bs generalizing n a x with
  | nil =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    have e (u : Row) : front u (elapsed []) = u := by funext i; simp [front,run,elapsed]
    simp only [e]
    exact ⟨h.replace ok.1 ok.2,fun _ hy i hi => hy _ (by omega)⟩
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      have move {u : Row} (hu : Has u j n a) : Has (front u 1) j (n-2) (evolve a 1) := by
        intro i hi
        rw [hu.after (m:=n-2) 1 (by omega) i hi,front]
        congr 1; omega
      have next := ih (move h) ok.2
      simp only [elapsed,Bool.false_eq_true,↓reduceIte,combine]
      refine ⟨next.1,fun u hu => next.2 _ ?_⟩
      apply match_next (move h) (move (copy h hu))
      intro i hi
      exact prior (t:=1) hu (by omega) _ (by omega)
    | true =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
      let m := n - loss ((a >>> (n-6)) &&& 63)
      have small : loss ((a >>> (n-6)) &&& 63) ≤ n := by
        have bound : loss ((a >>> (n-6)) &&& 63) ≤ 7 := Nat.and_le_right
        by_cases hn : n=6
        · have safe : ∀ u : Fin 64, loss u.val ≤ 6 := by decide +kernel
          rw [hn]
          exact safe ⟨_,Nat.lt_succ_of_le Nat.and_le_right⟩
        omega
      have move {u : Row} (hu : Has u j n a) :
          Has (front u 3) j m (evolve (a &&& ones n) 3) := by
        intro i hi
        rw [hu.three ok.1 (m:=m) (by unfold m;omega) i hi,front]
        congr 1; omega
      have next := ih (move h) ok.2
      simp only [elapsed,↓reduceIte,combine]
      refine ⟨next.1,fun u hu => next.2 _ ?_⟩
      apply match_next (move h) (move (copy h hu))
      intro i hi
      exact prior (t:=3) hu (by omega) _ (by omega)

/-- An instruction consumes the bits in its width. Its remaining
left exterior is independent of any data to its right. -/
def Protected (o : Op) := ∀ {x y : Row}, o.Present x →
  Same x y 0 → Same (o.turn x) (o.turn y) 0

theorem protects {o : Op} {bs : List Bool} (time : elapsed bs = o.ticks)
    (ok : check 0 0 o.width o.bits bs = true) : Protected o := by
  intro u v cmd eq i neg
  have p := (sound cmd ok).2 v (by rw [show -(o.width:Int)+o.width=0 by omega]; exact eq) (-o.width+i) (by omega)
  rw [time,front,front,show -(o.width:Int)+i+o.ticks = i+o.ticks-o.width by omega] at p
  exact p

theorem advance {o : Op} (safe : Protected o) {n : Nat} {target : Row}
    (pins : Op.Pins x (o.width+n) (o.fill target n)) :
    o.Present x ∧ Op.Pins (o.turn x) n target := by
  obtain ⟨cmd,ok⟩ := o.fills target n
  have actual : o.Present x := by
    intro i hi
    rw [pins _ (by omega) (by omega)]
    exact cmd i hi
  refine ⟨actual, ?_⟩
  let u : Row := fun i => if i < 0 then x i else o.fill target n i
  intro i hi lo
  rw [safe (y:=u) actual (fun k h => (if_pos h).symm) i lo, ← ok i hi lo]
  unfold Op.turn
  apply light_cone
  intro k lower _
  unfold u
  split
  · exact pins k (by omega) (by omega)
  · rfl

theorem moved {o : Op} {bs : List Bool} (cmd : o.Present x) (h : Has x 0 n a)
    (time : elapsed bs = t)
    (ok : check w z (o.width+n) (join 1 o.width o.bits a) bs = true) :
    Has (atSite (front x t) (-o.width)) 0 w z := by
  have a' : Has x (-(o.width:Int)+o.width) n a := by rw [show -(o.width:Int)+o.width=0 by omega]; exact h
  have p := (sound (Has.append cmd a') ok).1
  rw [time] at p
  intro i hi
  simpa [atSite] using p i hi

end Rule30.PhaseReader.Memory.Route.Strip
