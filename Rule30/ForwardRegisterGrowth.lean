import Rule30.ForwardRegisterLink

/-!
One sequence of linked boards with increasing control arity and
unboundedly many pairs per board. A wider setting is taken as soon
as the index can pay for the next finite search. The level advance
is exactly the number of control bits, so every receiver starts
on the actual answer ray of its predecessor.
-/
namespace Rule30.ForwardRegister
open RingScan
open ForwardQuarter (marker scale)
open ForwardWall (Edge)

structure Level where
  i : Nat
  w : Nat

def spacing (w : Nat) := 2*w+3
def budget (w : Nat) := (w+(4*w+2))*2^(4*w+2)*2^w+spacing w
def Level.next (l : Level) : Level :=
  ⟨l.i+l.w,if budget (l.w+1)≤l.i+l.w then l.w+1 else l.w⟩

def level : Nat → Level
  | 0 => ⟨budget 1,1⟩
  | j+1 => (level j).next

variable {x : Tape} {f i j : Nat}

theorem growth (j : Nat) :
    (level (j+1)).i=(level j).i+(level j).w ∧ (level j).w≤(level (j+1)).w := by
  rw [level,Level.next]
  constructor
  · rfl
  dsimp only
  split <;> omega

theorem ready (j : Nat) :
    0<(level j).w ∧ j≤(level j).i ∧ budget (level j).w≤(level j).i := by
  induction j with
  | zero => exact ⟨Nat.zero_lt_succ _,Nat.zero_le _,Nat.le_refl _⟩
  | succ j ih =>
    have q := growth j
    refine ⟨by omega,by omega,?_⟩
    rw [level,Level.next]
    dsimp only
    split <;> omega

theorem monotone (e : i≤j) : (level i).w≤(level j).w := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step j _ ih => exact Nat.le_trans ih (growth j).2

theorem unbounded (n : Nat) : ∃ j, ∀ k≥j, n≤(level k).w := by
  induction n with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨j,a⟩ := ih
    let l := j+budget (n+1)
    have x : n≤(level l).w := a _ (by unfold l;omega)
    have z : budget (n+1)≤(level l).i := by
      have t := (ready l).2.1
      exact Nat.le_trans (Nat.le_add_left _ j) t
    have w : n+1≤(level (l+1)).w := by
      by_cases r : n=(level l).w
      · rw [level,Level.next]
        dsimp only
        rw [←r,if_pos (by omega)]
        exact Nat.le_refl _
      have := (growth l).2
      omega
    exact ⟨l+1,fun _ e => Nat.le_trans w (monotone e)⟩

def raw (x : Tape) (f j : Nat) : Board :=
  ⟨x,marker x f,(level j).i,(level j).w,4*(level j).w⟩
def first (x : Tape) (f j : Nat) := (raw x f j).start (spacing (level j).w)
def gap (x : Tape) (f j : Nat) := (raw x f j).gap (spacing (level j).w)
def board (x : Tape) (f j : Nat) := (raw x f j).shift (first x f j)

theorem Board.slack (b : Board) {q : Nat} (e : b.bits+q≤b.i) :
    b.start q+b.gap q+q<b.P := by
  have a := b.slots q
  have t : q≤q*2^b.bits := by
    have c := Nat.mul_le_mul_left q (Nat.two_pow_pos b.bits)
    rwa [Nat.mul_one] at c
  have z : q*2^b.bits<2^q*2^b.bits :=
    Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
  rw [←Nat.pow_add] at z
  have w := Nat.pow_le_pow_right (by decide : 0<2) (show q+b.bits+1≤10+b.i by omega)
  rw [Nat.pow_succ,Nat.mul_two] at w
  unfold gap P ForwardQuarter.period
  omega

theorem available (e : Edge x f) (j : Nat) :
    let b := board x f j
    let g := gap x f j
    spacing b.n≤g ∧ first x f j+g+spacing b.n<b.P ∧ Clock b g := by
  let b := raw x f j
  have a : b.Valid := scale e
  have r : b.bits+spacing b.n≤b.i := (ready j).2.2
  have t := a.located (q:=spacing b.n) (by unfold spacing;omega) r
  exact ⟨t.2.1,b.slack r,t.2.2⟩

theorem joined (e : Edge x f) (j : Nat) :
    Link x (board x f j) (board x f (j+1)) (first x f j) (first x f (j+1))
      (gap x f j) (gap x f (j+1)) := by
  obtain ⟨_,a,c⟩ := available e j
  obtain ⟨_,d,h⟩ := available e (j+1)
  refine ⟨c,h,rfl,rfl,by omega,by omega,?_,?_⟩
  · change marker x f ((level (j+1)).i+0)=marker x f ((level j).i+(level j).w)
    rw [Nat.add_zero,(growth j).1]
  change ForwardQuarter.period (level (j+1)).i=_
  rw [(growth j).1]
  exact (raw x f j).size (level j).w

end Rule30.ForwardRegister
