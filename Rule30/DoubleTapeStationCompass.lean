import Rule30.DoubleTapeStationAlarm

/-! Consume an actual east marker from the Compass counter. If the
residual count is zero a fixed stationary alarm starts immediately.
For a positive residual the clock acquires a 303-tick phase offset.
Every later event at that station is certified, with an arbitrary
upper continuation of the incoming marker. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station
open Ruler Two.Feedback.Five
set_option Elab.async false

def launch (s : Script) (n : Nat) (x : Row) :=
  FromRay.install (full false x) (-5) (2020*n) (tape s 0)
def mount (s : Script) (n : Nat) (x : Row) := shift (launch s n x) (2020*n)

variable {s : Script} {x y : Row} {c n : Nat}

theorem launch.original (s : Script) (n : Nat) (x : Row) (j : Int) (lo : 0≤j) :
    launch s n x j=x j := by
  rw [launch,FromRay.high _ _ _ _ _ (by omega),full,if_neg (by omega)]

theorem mount.arrive (s : Script) (n : Nat) (x : Row) :
    run (mount s n x) (2020*n)=frame (launch s n x) (2020*n) := by
  funext i
  rw [mount,show shift (launch s n x) (2020*n)=
    (fun j => launch s n x (j-(-(2020*(n:Int))))) by funext j;rw [shift];congr 1;omega,
    Recurrent.translate,frame,show i- -(2020*↑n)=i+↑(2020*n:Nat) by omega]

theorem launch.low (s : Script) (n : Nat) (x : Row) :
    Down (frame (launch s n x) (2020*n)) (tape s 0) := by
  intro i hi
  rw [shift,launch,FromRay.low _ _ _ _ _ (by omega),show i+ -5- -5=i by omega]

theorem launch.same (s : Script) (n : Nat) (x : Row) (t : Nat) (i : Int) (lo : -5≤i) :
    frame (launch s n x) t i=frame (full false x) t i :=
  Ruler.same (FromRay.high _ _ _ _) _ _ lo

theorem approach (h : Record c x) (pos : 0<c) (ge : 9*n≤c) :
    Lane .right (frame (full false x) (2020*n)) (2020*n) (202*(c-9*n:Nat)-5) := by
  have v := h.noKick
  rw [form,gap,if_neg (by omega),if_neg (by omega)] at v
  have u := (v.right (202*n)).1
  rwa [Nat.zero_add,show 10*(202*n)=2020*n by omega,
    show (202:Int)*↑c-5-9*↑(202*n:Nat)=202*↑(c-9*n:Nat)-5 by omega] at u

theorem launch.signal (s : Script) (h : Record c x) (pos : 0<c) (ge : 9*n≤c) :
    Signal (frame (launch s n x) (2020*n)) true (decide (9*n<c)) := by
  have e := approach h pos ge
  intro i hi
  rw [launch.same _ _ _ _ _ (by omega)]
  by_cases eq : c=9*n
  · rw [show 202*↑(c-9*n:Nat)-5= (-5:Int) by omega] at e
    rw [decide_eq_false (by omega)] at hi ⊢
    exact e.2.1.1 _ hi
  rw [decide_eq_true (by omega)] at hi ⊢
  change i<18 at hi
  rw [e.early _ (by omega),stock,bit.same (j:=90+i) (by omega)]
  have f (i : Fin 18) : bit (90+i.val)=(146105:Nat).testBit i.val := by
    decide +revert +kernel
  exact f ⟨i,hi⟩

theorem mount.live (s : Script) (h : Record c x) (pos : 0<c) (ge : 9*n≤c) :
    Live (run (mount s n x) (2020*n)) s 0 (decide (9*n<c)) := by
  rw [mount.arrive]
  exact ⟨launch.low _ _ _,true,launch.signal s h pos ge⟩

theorem launch.common (s : Script) (h : Record c x) (g : Record (9*n) y)
    (pos : 0<n) (ge : 9*n≤c) :
    ∀ i<0, launch s n x i=launch s n y i := by
  have protect {z : Row} {d : Nat} (a : Record d z) (l : 9*n≤d)
      (t : Nat) (lt : t<2020*n) (i : Int) (lo : -5≤i) (hi : i< -3) :
      frame (launch s n z) t i=stock t i := by
    have v := a.noKick
    rw [form,gap,if_neg (by omega),if_neg (by omega)] at v
    have f := (v.right (202*n)).2 t (by omega) i (by omega)
    rw [launch.same _ _ _ _ _ lo]
    simpa using f
  have identical : ∀ i< -5, frame (launch s n x) (2020*n) i=frame (launch s n y) (2020*n) i := by
    intro i lt
    rw [launch,launch,FromRay.low _ _ _ _ _ lt,FromRay.low _ _ _ _ _ lt]
  have descend (k : Nat) : ∀ i : Int, -5-↑k≤i → i<0 → launch s n x i=launch s n y i := by
    induction k with
    | zero =>
      intro i lo hi
      rw [launch,launch,FromRay.high _ _ _ _ _ (by omega),FromRay.high _ _ _ _ _ (by omega),
        full,full,if_pos hi,if_pos hi]
    | succ k ih =>
      intro i lo hi
      by_cases a : -5-↑k≤i
      · exact ih _ a hi
      have edge (u : Nat) (lt : u<2020*n) (j : Int) (l : -5≤j) (r : j< -3) :=
        (protect h ge u lt j l r).trans (protect g (Nat.le_refl _) u lt j l r).symm
      have eq (u : Nat) (lt : u<2020*n) : ∀ j : Int, i<j → j< -3 →
          frame (launch s n x) u j=frame (launch s n y) u j := by
        induction u with
        | zero =>
          intro j l r
          rw [Ruler.origin,Ruler.origin]
          exact ih _ (by omega) (by omega)
        | succ u step =>
          intro j l r
          by_cases up : -5≤j
          · exact edge _ lt _ up r
          rw [add,add,tick,tick,step (by omega) _ l r,
            step (by omega) _ (by omega) (by omega),step (by omega) _ (by omega) (by omega)]
      have back (u : Nat) (le : u≤2020*n) :
          (frame (launch s n x) u i ^^ frame (launch s n y) u i)=
          (launch s n x i ^^ launch s n y i) := by
        induction u with
        | zero => rw [Ruler.origin,Ruler.origin]
        | succ u step =>
          rw [add,add,tick,tick,eq u (by omega) (i+1) (by omega) (by omega),
            eq u (by omega) (i+2) (by omega) (by omega),
            show ∀ a b c : Bool, ((a ^^ c) ^^ (b ^^ c))=(a ^^ b) by decide]
          exact step (by omega)
      have b := back (2020*n) (Nat.le_refl _)
      rw [identical i (by omega)] at b
      exact (show ∀ a b c : Bool, (a ^^ a)=(b ^^ c) → b=c by decide) _ _ _ b
  exact fun i hi => descend (-i).toNat i (by omega) hi

theorem mount.read (h : Record c x) (pos : 0<c) (ge : 9*n≤c) (u : Nat) :
    alarm.fires (run (mount high n x) (2020*n+u)) ↔
      ∃ k, u=606*k+offset (decide (9*n<c)) := by
  rw [run_add]
  exact (mount.live high h pos ge).count _

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Station
