import Rule30.Quad.Remote
import Rule30.Cascade

/-!
At any round boundary retain one ray for each earlier sample.
Changing the first differing write changes exactly that ray at its
rightmost difference, even after arbitrary later writes. A delayed
read can therefore use the actual row as an archive.
-/
namespace Rule30.Quad.Remote.Store
open Compact (processor)
open Fresh (assign)

abbrev Stream := Nat → Bool

def samples (x : Row) (i : Nat) := run x (tick i) 1
def row (x : Row) (u : Stream) : Nat → Row
  | 0 => x
  | n+1 => send (row x u n) (u n)

def tape (a : Nat) (u : Stream) : Nat → Nat
  | 0 => a
  | n+1 => next (tape a u n) (u n)

def site (n i : Nat) : Int := 1+↑(n*272)-↑(tick i)

variable {x y : Row} {a : Nat} {u v : Stream} {n i : Nat} {j : Int}

theorem live (s : State x a) (u : Stream) (n : Nat) : State (row x u n) (tape a u n) := by
  induction n with
  | zero => exact s
  | succ n ih => exact ih.send _

theorem ordinary (x : Row) (n : Nat) : row x (samples x) n=run x (n*272) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [row,ih,samples,tick,run_add,actual,←run_add,Nat.succ_mul]

theorem unchanged (x : Row) (h : ∀ k<n, u k=v k) : row x u n=row x v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [row,row,ih (fun k hk => h k (by omega)),h n (by omega)]

theorem time (h : i<n) : tick i+237≤n*272 := by unfold tick;omega

theorem spacing (h : i<n) : 238≤site n i := by unfold site tick;omega

private theorem written (x : Row) {b c : Bool} (ne : b≠c) :
    Rightmost (send x b) (send x c) 238 := by
  have q : Rightmost (issue x b) (issue x c) 1 := by
    constructor
    · rwa [issue,issue,assign,assign,if_pos rfl,if_pos rfl]
    intro k hk
    rw [issue,issue,assign,assign,if_neg (by omega),if_neg (by omega)]
  exact q.after 237

private theorem later (h : Rightmost x y j) (pos : 1<j) (b c : Bool) :
    Rightmost (send x b) (send y c) (j+272) := by
  have d := h.after 35
  have q : Rightmost (issue x b) (issue y c) (j+↑(35:Nat)) := by
    constructor
    · rw [issue,issue,assign,assign,if_neg (by omega),if_neg (by omega)]
      exact d.1
    intro k hk
    rw [issue,issue,assign,assign,if_neg (by omega),if_neg (by omega)]
    exact d.2 k hk
  rw [show j+272=j+↑(35:Nat)+↑(237:Nat) by omega]
  exact q.after 237

theorem stored (x : Row) (prior : ∀ k<i, u k=v k) (ne : u i≠v i) (hi : i<n) :
    Rightmost (row x u n) (row x v n) (site n i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [row,row]
    by_cases e : i=n
    · subst n
      rw [unchanged x prior,show site (i+1) i=238 by unfold site tick;omega]
      exact written _ ne
    have b := spacing (show i<n by omega)
    rw [show site (n+1) i=site n i+272 by unfold site;omega]
    exact later (ih (by omega)) (by omega) _ _

theorem remains (x : Row) (prior : ∀ k<i, u k=v k) (ne : u i≠v i)
    (hi : i<n) (t : Nat) :
    Rightmost (run (row x u n) t) (run (row x v n) t) (site n i+↑t) :=
  (stored x prior ne hi).after t

theorem fresh (x : Row) (u : Stream) (i : Nat) (r : Int) :
    ∃ n, i<n ∧ r<site n i ∧ ∀ m≥n, ∀ v : Stream,
      (∀ k<i, u k=v k) → u i≠v i → Rightmost (row x u m) (row x v m) (site m i) := by
  refine ⟨i+r.toNat+1,by omega,?_,?_⟩
  · unfold site tick;omega
  intro m hm v h ne
  exact stored x h ne (by omega)

theorem blank (x : Row) (r : Int) (h : ∀ j>r, x j=false) (t : Nat) :
    ∀ i>r+↑t, run x t i=false := by
  intro i hi
  have z := Cascade.ahead x r h t (r+↑t-i) (by omega)
  rwa [Cascade.frame,show r+↑t-(r+↑t-i)=i by omega] at z

theorem bounded (x : Row) (r : Nat) (h : ∀ j>(r:Int), x j=false) (u : Stream) (n : Nat) :
    ∀ i>(r:Int)+↑(n*272), row x u n i=false := by
  induction n with
  | zero => simpa [row] using h
  | succ n ih =>
    have g : ∀ i>(r:Int)+↑(n*272)+↑(35:Nat), issue (row x u n) (u n) i=false := by
      intro i hi
      rw [issue,assign,if_neg (by omega)]
      exact blank _ _ ih _ _ hi
    rw [row,send,show (r:Int)+↑((n+1)*272)=(r:Int)+↑(n*272)+↑(35:Nat)+↑(237:Nat) by omega]
    exact blank _ _ g _

end Rule30.Quad.Remote.Store
