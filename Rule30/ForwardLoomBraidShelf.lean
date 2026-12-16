import Rule30.ForwardLoomBraidStation

/-! Each checkpoint restores every earlier cell of interest on its
own right-moving ray. The live gate occupies a fresh western interval
and its actual result feeds the next ordinary turn. -/
namespace Rule30.ForwardLoom.Braid.Shelf

def depth (n : Nat) := 31+22*n
def span (n : Nat) := 2^(depth n)
def pick : Nat → Nat
  | 0 => 0
  | n+1 => pick n+span (pick n)
def clock (n : Nat) := 12*pick n
def address (n : Nat) := pos (pick n)

theorem wide (n : Nat) : 2≤span n :=
  Nat.pow_le_pow_right (by decide : 0<2) (show 1≤depth n by unfold depth;omega)

theorem gap {i n : Nat} (h : i<n) : pick i+2≤pick n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have e := wide (pick n)
    rw [pick]
    by_cases u : i=n
    · rw [u];omega
    have := ih (by omega)
    omega

theorem apart {i n : Nat} (h : i<n) : address n+8<address i-22 := by
  have := gap h
  unfold address pos
  omega

theorem ordered {i n : Nat} (h : i≤n) : pick i≤pick n := by
  rcases Nat.eq_or_lt_of_le h with e|l
  · rw [e];omega
  have := gap l
  omega

variable {x : Row} {p : Tape} {a : Bool} {n : Nat} {h : Nat → Record}

theorem Blank.returned (b : Blank x) (k : Nat) {i : Int} (lo : pos k-22≤i) :
    east x (12*span k) i=x i := by
  have l : 8-i<↑(depth k) := by unfold pos at lo;unfold depth;omega
  have g (m : Nat) : Cascade.frame x 8 (m*span k) (8-i)=x i := by
    induction m with
    | zero => simp [Cascade.frame,run];congr 1;omega
    | succ m ih =>
      rw [Nat.succ_mul,span,Cascade.prefix_period x 8 b _ _ _ l]
      exact ih
  have e := g 12
  rw [Cascade.frame,show 8+↑(12*span k:Nat)-(8-i)=↑(12*span k:Nat)+i by omega] at e
  exact e

def Tape.history (p : Tape) (a : Bool) (i : Nat) := p.log a (pick i)

structure Board (x : Row) (p : Tape) (a : Bool) (n : Nat) (h : Nat → Record) : Prop where
  blank : Blank x
  frontier : Live x p a (pick n)
  old : ∀i, i<n → Slot x (address i) (h i)
  future : ∀i, n≤i → h i=p.history a i

theorem Tape.opening (p : Tape) (a : Bool) : Board (p.row a) p a 0 (p.history a) :=
  ⟨p.blank a,p.initial a,fun _ l => by omega,fun _ _ => rfl⟩

theorem Board.all (g : Board x p a n h) (i : Nat) (l : i≤n) : Slot x (address i) (h i) := by
  rcases Nat.eq_or_lt_of_le l with e|u
  · rw [e,g.future n (by omega)]
    exact g.frontier.slot
  exact g.old i u

theorem Board.next (g : Board x p a n h) :
    Board (east x (12*span (pick n))) p a (n+1) h := by
  refine ⟨g.blank.later _,g.frontier.after _,?_,fun i l => g.future i (by omega)⟩
  intro i u
  apply (g.all i (by omega)).same
  intro j b _
  have z := ordered (show i≤n by omega)
  apply g.blank.returned
  unfold address pos at b
  unfold pos
  omega

theorem Board.later (g : Board x p a n h) {m : Nat} (l : n≤m) :
    Board (east x (clock m-clock n)) p a m h := by
  induction m with
  | zero =>
    have e : n=0 := by omega
    subst n
    rw [Nat.sub_self,east_zero];exact g
  | succ m ih =>
    by_cases e : n=m+1
    · subst n;rw [Nat.sub_self,east_zero];exact g
    have z := ordered (show n≤m by omega)
    have t : clock (m+1)-clock n=clock m-clock n+12*span (pick m) := by
      rw [clock,pick];unfold clock;omega
    rw [t,east_add]
    exact (ih (by omega)).next

theorem Tape.growing (p : Tape) (a : Bool) (n : Nat) :
    Board (east (p.row a) (clock n)) p a n (p.history a) := by
  have e := (p.opening a).later (show 0≤n by omega)
  rwa [show clock 0=0 by rfl,Nat.sub_zero] at e

theorem simultaneous (p : Tape) (a : Bool) {i n : Nat} (e : i≤n) :
    let t := clock n
    let j := ↑t+address i
    let u := pick i
    let x := p.row a
    run x t (j+8)=p.acc a u ∧ run x t j=p.data u ∧
      run x (t+12) (j-2)=p.acc a (u+1) ∧ run x (t+12) (j-10)=p.data (u+1) := by
  have z := ((p.growing a n).all i e).read
  rw [east,view_run,view,view,view,view,←run_add] at z
  dsimp only
  rw [show ↑(clock n)+address i+8=↑(clock n)+(address i+8) by omega,
    show ↑(clock n)+address i-2=↑(clock n)+(address i-2) by omega,
    show ↑(clock n)+address i-10=↑(clock n)+(address i-10) by omega]
  exact z

end Rule30.ForwardLoom.Braid.Shelf
