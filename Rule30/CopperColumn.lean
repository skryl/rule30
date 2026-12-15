import Rule30.CopperChannel

/-! One fixed column during a single flight. All sufficiently
early samples are zero. At the parity-independent lag the tap
is complemented. No lower cell is needed for this reading. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass
open Queue (Panel)
open HeadContact (Clear)

variable (q : Panel) (j : Nat) {x : Row}

theorem column (h : q.clear j x=true) (t : Nat) (a : t<lag q j) :
    run x t (site q j)=decide (2*t+1=q.distance j) := by
  have b := ((q.blank ..).mp h)
  have d := (q.geometry j).2.1
  rcases Nat.eq_or_lt_of_le (show 2*t+1≤q.distance j by unfold lag at a;omega) with e | f
  · rw [decide_eq_true e,site,show q.distance j/2=t by omega]
    have z := (corridor q x j h).2
    have p := (HeadContact.reaches_iff b.1).mpr z (2*t)
    by_cases v : t=0
    · simpa [v,run] using b.1
    have w := p (by omega) (by omega)
    rw [(HeadContact.pair ..).1] at w
    simpa using w
  rw [decide_eq_false (by omega)]
  have u : ∀ i, site q j-↑t≤i → i≤site q j+↑t → x i=false := by
    intro i l r
    apply b.2 <;> unfold site at * <;> omega
  have blank : ∀ n i, run (fun _ => false) n i=false := by
    intro n
    induction n with
    | zero => intro i;rfl
    | succ n ih => intro i;simp [run,step,ih,localRule]
  exact (light_cone (y:=fun _ => false) u).trans (blank ..)

theorem localBit (h : q.clear j x=true) (y : Row)
    (same : ∀ i, q.tap j<i → i≤q.source → y i=x i) :
    run y (lag q j) (site q j)=(!y (q.tap j)) := by
  have c : q.clear j y=true := by
    rw [Queue.Panel.clear,q.band]
    exact fun i l r => (same i l r).trans ((q.band ..).mp h i l r)
  exact passage q y j c

theorem invert (h : q.clear j x=true) :
    run (flip x (q.tap j)) (lag q j) (site q j)=(!run x (lag q j) (site q j)) := by
  rw [localBit q j h _ (fun i l _ => by simp [flip,show i ≠ q.tap j by omega]),passage q x j h]
  simp [flip]

theorem transmit (l : Nat) (h : q.touch x l) (a : j+2≤l) (t i : Nat)
    (s : 2*t≤q.distance j) (b : 2*i≤depth q j l) :
    let r := q.tap j+↑t
    let y := run x t
    west y r i=(decide (2*i=depth q j l) ^^ y r) ∧
      west (flip y r) r i=(!west y r i) := by
  have g := (reach q x j l h a).1
  exact channel (path q j l h a t s) i b (by unfold depth;omega)

end Rule30.Copper
