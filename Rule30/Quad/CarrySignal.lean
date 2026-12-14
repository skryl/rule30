import Rule30.Quad.CarryRepair

/-!
A single changed answer can reverse every subsequent observation
under sparse restorations. Each restoration copies only ordinary
values and uses a fixed interval above site 1. No data are written
in the ordinary evolution.
-/
namespace Rule30.Quad.Carry
open Compact (AtRead alarm processor)
open Fresh (assign)
open Station (Ready)
open Parity.Choice (Pair toggle)

variable {x y : Row} {j : Int} {n : Nat}

def compare (x y : Row) : Nat → Row
  | 0 => y
  | n+1 => repair (run x (n*272)) (compare x y n)

theorem actualOrbit (x : Row) (n : Nat) : compare x x n=run x (n*272) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [compare,ih,original,←run_add,Nat.succ_mul]

theorem contrast (p : Pair x y) (n : Nat) :
    Pair (run x (n*272)) (compare x y n) := by
  induction n with
  | zero => exact p
  | succ n ih => rw [compare,Nat.succ_mul,run_add];exact preserve ih

theorem remains (h : Rightmost x y j) (low : 1≤j) :
    Rightmost (run x 272) (repair x y) (j+↑(272:Nat)) := by
  obtain ⟨k,z,t,e,_,bound⟩ := masked x y
  have r := h.after k
  have q (i : Int) (hi : j+↑k≤i) : z i=run y k i := by
    apply Classical.byContradiction
    intro bad
    have u := bound i bad
    omega
  have w : Rightmost (run x k) z (j+↑k) := by
    constructor
    · rw [q _ (by omega)]
      exact r.1
    intro i hi
    rw [q i (by omega)]
    exact r.2 _ hi
  have v := w.after (272-k)
  rw [←run_add,show k+(272-k)=272 by omega,
    show j+↑k+↑(272-k)=j+↑(272:Nat) by omega] at v
  rw [e]
  exact v

theorem retained (h : Rightmost x y j) (low : 1≤j) (n : Nat) :
    Rightmost (run x (n*272)) (compare x y n) (j+↑(n*272)) := by
  induction n with
  | zero => simpa [run,compare] using h
  | succ n ih =>
    rw [compare,Nat.succ_mul,run_add,Int.natCast_add,←Int.add_assoc]
    exact remains ih (by omega)

theorem inversion (h : AtRead x) (n : Nat) :
    let y := compare x (toggle x 1) n
    let u := run x (n*272)
    y 1=(!(u 1)) ∧
    (alarm.fires y ↔ ¬alarm.fires u) ∧
    Ready (run y 237) processor (u 1) ∧
    Rightmost u y (1+↑(n*272)) := by
  have p : Pair x (toggle x 1) :=
    ⟨h,writeRead h _,by simp [toggle,assign]⟩
  have e := contrast p n
  have r : Rightmost x (toggle x 1) 1 := by
    constructor
    · simp [toggle,assign]
    intro i hi
    rw [toggle,assign,if_neg (by omega)]
  exact ⟨e.2.2,e.detector,e.restore.1,retained r (by decide) n⟩

theorem fixedReports (a i n : Nat) :
    alarm.fires (compare (sample a i) (toggle (sample a i) 1) n) ↔
        ¬alarm.fires (sample a (i+n)) := by
  have p := (inversion (valid a i) n).2.1
  have e : run (sample a i) (n*272)=sample a (i+n) := by
    rw [sample,sample,←run_add,show Parity.date i+n*272=Parity.date (i+n) by
      unfold Parity.date;omega]
  rwa [e] at p

end Rule30.Quad.Carry
