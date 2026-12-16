import Rule30.ForwardLoomAtlasLaunch

/-! At every checkpoint all answers through the current index are real
bits on one ordinary Rule 30 row. They recur at every positive multiple
of a length-only period, translated east by the elapsed time. -/
namespace Rule30.ForwardLoom.Atlas
open Braid.Scan

def cell (x : Row) (t i : Nat) := run x t (↑t+ray i)

variable {i n : Nat} {x : Row}

theorem restore (h : ∀j,17<j → x j=false) (l : i≤n) (t m : Nat) :
    cell x (t+m*period (pick n)) i=cell x t i := by
  have z := ordered l
  have g : 17-ray i<↑(depth (pick n)) := by unfold ray depth;omega
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,←ih]
    have p := Cascade.prefix_period x 17 h _ (t+m*period (pick n)) _ g
    simp only [Cascade.frame,show ∀a : Nat,17+↑a-(17-ray i)=↑a+ray i by intro a;omega] at p
    exact p

theorem row (w : Nat → Bool) (l : i≤n) :
    cell (start w) (stamp n) i=value w i := by
  induction n with
  | zero =>
    have : i=0 := by omega
    subst i
    exact serial w 0
  | succ n ih =>
    by_cases e : i=n+1
    · rw [e];exact serial w _
    have z : i≤n := by omega
    by_cases f : n=0
    · have : i=0 := by omega
      subst i n
      exact firstAgain w
    have h := later (show 0<n by omega)
    have a : stamp (n+1)=stamp n+15*period (pick n) := by
      rw [stamp,pick,repeatGap (show 0<pick n from h),stamp];omega
    rw [a,restore (rightBlank w) z,ih z]

def time (n m : Nat) := stamp n+m*period (pick n)
def finite (w : Nat → Bool) (n : Nat) : Row :=
  fun j => if j<ray n then false else start w j

theorem extent (w : Nat → Bool) (n : Nat) (j : Int) (h : j<ray n ∨ 17<j) :
    finite w n j=false := by
  rw [finite]
  split
  · rfl
  exact rightBlank w _ (by omega)

theorem simultaneous (w : Nat → Bool) (l : i≤n) (m : Nat) :
    cell (start w) (time n m) i=value w i := by
  rw [time,restore (rightBlank w) l,row w l]

theorem bounded (w : Nat → Bool) (l : i≤n) (m : Nat) :
    cell (finite w n) (time n m) i=value w i := by
  rw [←simultaneous w l m]
  apply light_cone
  intro j a _
  have := ordered l
  unfold ray at a
  rw [finite,if_neg (by unfold ray;omega)]

theorem snapshot (v : Row) (j : Int) (l : i≤n) (m : Nat) :
    run (finite (fromSite v j) n) (time n m) (↑(time n m)+ray i)=step110 v (j+↑i) := by
  rw [show run _ _ _=_ from bounded (fromSite v j) l m,value,step110]
  unfold fromSite
  congr 2 <;> omega

end Rule30.ForwardLoom.Atlas
