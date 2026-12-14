import Rule30.Quad.RemoteStore

/-!
Exact reappearance of all earlier write windows in order on one
ordinary orbit. After the last write there are no further replacements.
The same theorem applies to every stream of diagnostic comparisons.
-/
namespace Rule30.Quad.Remote.Store
open Fresh (assign)

def Same (x y : Row) (j : Int) := ∀ i≥j, x i=y i
def view (x : Row) (j : Int) : Row := fun i => x (j+i)

variable {x y : Row} {r n i m : Nat} {u : Stream} {j : Int}

theorem Same.after (h : Same x y j) (t : Nat) : Same (run x t) (run y t) (j+↑t) := by
  induction t with
  | zero => simpa [run] using h
  | succ t ih =>
    intro i hi
    rw [run,run,step,step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem view_run (x : Row) (j : Int) (t : Nat) :
    run (view x j) t=view (run x t) j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,ih]
    funext i
    rw [view,step,step,view,view,view]
    congr 2 <;> omega

def moment (x : Row) (u : Stream) (i : Nat) := issue (row x u i) (u i)
def delay (n i : Nat) := n*272-tick i

theorem age (h : i<n) : 237≤delay n i ∧ delay n i+tick i=n*272 := by
  unfold delay tick;omega

theorem held (x : Row) (u : Stream) (h : i<n) :
    Same (row x u n) (run (moment x u i) (delay n i)) (-250+↑(delay n i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : i=n
    · subst n
      rw [show delay (i+1) i=237 by unfold delay tick;omega,row]
      exact fun _ _ => rfl
    have hi : i<n := by omega
    have a := (age hi).1
    have s := (ih hi).after 35
    have t : Same (issue (row x u n) (u n))
        (run (run (moment x u i) (delay n i)) 35) (-250+↑(delay n i)+↑(35:Nat)) := by
      intro k hk
      rw [issue,assign,if_neg (by omega)]
      exact s k hk
    have p := t.after 237
    rw [←run_add,←run_add,
      show delay n i+35+237=delay (n+1) i by unfold delay tick;omega,
      show (-250:Int)+↑(delay n i)+↑(35:Nat)+↑(237:Nat)= -250+↑(delay (n+1) i)
        by unfold delay tick;omega] at p
    exact p

theorem front (x : Row) (u : Stream) (b : ∀ j>↑r, x j=false) (i : Nat) :
    ∀ k>(r:Int)+↑(tick i), moment x u i k=false := by
  intro k hk
  unfold tick at hk
  rw [moment,issue,assign,if_neg (by omega)]
  exact blank _ _ (bounded x r b u i) 35 k (by omega)

def replay (x : Row) (u : Stream) (n m i : Nat) :=
  view (run (row x u n) (2^m+tick i-n*272)) (↑(2^m:Nat))

theorem window (x : Row) (u : Stream) (b : ∀ j>↑r, x j=false)
    (h : i<n) (large : r+n*272+14≤m) :
    Same (replay x u n m i) (moment x u i) (-250) := by
  have z : n*272≤2^m := by have := Nat.lt_two_pow_self (n:=m);omega
  have d := (age h).2
  have p := (held x u h).after (2^m+tick i-n*272)
  have e : delay n i+(2^m+tick i-n*272)=2^m := by omega
  rw [←run_add,e] at p
  intro k hk
  rw [replay,view,p _ (by omega)]
  have c := Cascade.prefix_period (moment x u i) ((r:Int)+↑(tick i))
    (front x u b i) m 0 ((r:Int)+↑(tick i)-k) (by unfold tick;omega)
  rw [Cascade.frame,Cascade.frame,Nat.zero_add,
    show (r:Int)+↑(tick i)+↑(2^m:Nat)-((r:Int)+↑(tick i)-k)=↑(2^m:Nat)+k by omega,
    show (r:Int)+↑(tick i)+↑(0:Nat)-((r:Int)+↑(tick i)-k)=k by omega,run] at c
  exact c

theorem ordinary_window (x : Row) (b : ∀ j>↑r, x j=false)
    (h : i<n) (large : r+n*272+14≤m) :
    Same (view (run x (2^m+tick i)) (↑(2^m:Nat))) (run x (tick i)) (-250) := by
  have e := window x (samples x) b h large
  have z : n*272≤2^m := by have := Nat.lt_two_pow_self (n:=m);omega
  have q : moment x (samples x) i=run x (tick i) := by
    rw [moment,ordinary,samples,tick,run_add,issue]
    funext j
    rw [assign]
    split
    · subst j;rfl
    rfl
  rwa [replay,ordinary,←run_add,show n*272+(2^m+tick i-n*272)=2^m+tick i by omega,q] at e

end Rule30.Quad.Remote.Store
