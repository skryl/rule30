import Rule30.PentaKeelStrip

/-! Intervene once, just before a sample. The opposite service ray
then persists for every later ordinary tick, including between visits. -/
namespace Rule30.Penta.Keel
open HiddenTile.Ivy.Fifo (Word)
open Sail (panel)
set_option Elab.async false

def movie (x : Row) (t : Nat) (a : Int) (v : Nat) :=
  if v<t then run x v else run (change (run x t) a) (v-t)

def edited (x : Row) (u : Nat) (v : Nat) :=
  movie x (32*u) (site u) (32*v) (site v)

def follow (p : CTS.Program) (readout : Nat → Bool) (u : Nat) : Nat → Nat
  | 0 => u
  | i+1 => let v := follow p readout u i; step p v (readout v)

def reports (p : CTS.Program) (readout : Nat → Bool) (u : Nat) :=
  ∃i,alarm (follow p readout u i)=true

theorem edit (x : Row) (t : Nat) (a : Int) : movie x t a t=change (run x t) a := by
  rw [movie,if_neg (Nat.lt_irrefl _),Nat.sub_self,Rule30.run]

theorem front (x : Row) (t : Nat) (a : Int) (v : Nat) (l : t≤v) :
    Rightmost (movie x t a v) (run x v) (a+↑(v-t)) := by
  have h : Rightmost (change (run x t) a) (run x t) a := by
    exact ⟨by simp [change],fun i g => by rw [change,if_neg (by omega)]⟩
  have b := h.after (v-t)
  rw [←run_add,Nat.add_sub_of_le l] at b
  rw [movie,if_neg (by omega)]
  exact b

theorem transfer {w : Word} (h : w≠[]) {x : Row} (a : Has x w)
    (t v : Nat) (l : t≤v) (i : Int) (o : edge w.length+↑v≤i) :
    movie x t (edge w.length+↑t) v i=run (board (invert w)) v i := by
  have y := front x t (edge w.length+↑t) v l
  rw [show edge w.length+↑t+↑(v-t)=edge w.length+↑v by omega] at y
  have b := (opposite h).after v
  by_cases e : i=edge w.length+↑v
  · subst i
    rw [Bool.eq_not_of_ne y.1,preserved a _ _ (Int.le_refl _),Bool.eq_not_of_ne b.1]
  · have d : edge w.length+↑v<i := by omega
    rw [y.2 _ d,preserved a _ _ o,b.2 _ d]

def Signal (w : Word) (u : Nat) (readout : Nat → Bool) :=
  ∀v≥u,site v=edge w.length+↑(32*v) → readout v=bit (board w) v

theorem switch {w : Word} (h : w≠[]) {x : Row} (a : Has x w)
    {u : Nat} (c : site u=edge w.length+↑(32*u)) :
    Signal (invert w) u (edited x u) := by
  intro v l f
  rw [invertLength] at f
  rw [edited,c,bit]
  exact transfer h a _ _ (by omega) _ (by omega)

theorem walkMono (p : CTS.Program) (x : Row) (n i : Nat) (h : n≤i) :
    walk p x n≤walk p x i := by
  induction i with
  | zero => rw [show n=0 by omega];exact Nat.le_refl _
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le h with rfl|g
    · exact Nat.le_refl _
    refine Nat.le_trans (ih (by omega)) ?_
    cases l : alarm (walk p x i)
    · exact Nat.le_of_lt (causal p _ _ l).1
    rw [stopped p x l];exact Nat.le_refl _

theorem merge {w : Word} (p : CTS.Program) (n : Nat) (l : ready w.length≤n)
    {u : Nat} (a : walk p (board w) n=u) {r : Nat → Bool} (b : Signal w u r)
    (i : Nat) : follow p r u i=walk p (board w) (n+i) := by
  induction i with
  | zero => rw [follow,Nat.add_zero,a]
  | succ i ih =>
    have c := walkMono p (board w) n (n+i) (by omega)
    rw [a] at c
    rw [follow,ih,←Nat.add_assoc,walk.eq_2 _ _ (n+i)]
    rw [b _ c (oneRay p w _ (by omega))]

end Rule30.Penta.Keel
