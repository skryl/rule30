import Rule30.TrackSpoolTiles

/-! Combine independently chosen gates in one physical row. The
separation is chosen from the requested depth, never from the bit
values. All times through the final Y observation fit inside their
initial cones, including every padding cell. -/
namespace Rule30.TrackSpool.Depth
open HiddenTile.Ivy.Fifo (Word)
open Front
set_option Elab.async false
set_option maxHeartbeats 1200000

def maximum (d : Nat) := live d (d+1)
def horizon (d : Nat) := date (maximum d) true
def radius (d : Nat) := 2*horizon d+1000*maximum d+100
def pitch (d : Nat) : Int := 10*↑(radius d)
def center (d : Nat) (z : Int) (i : Nat) := z+pitch d*i

def install (d : Nat) (z : Int) : Word → Row
  | [] => Pulse.base z
  | b::bs => fun i => if i=z-2 then b else install d (z+pitch d) bs i
def near (x : Row) (d : Nat) (z : Int) (b : Bool) :=
  Lanes.agree x (Front.initial z b) z (radius d)
def Ready (x : Row) (d : Nat) (z : Int) (bs : Word) :=
  ∀ (n : Nat) (b : Bool),bs[n]?=some b → near x d (center d z n) b

theorem tall (d : Nat) : 100≤radius d := by unfold radius;omega
theorem positive (d : Nat) : 0<pitch d := by have := tall d;unfold pitch;omega

theorem step (d : Nat) (z : Int) (n : Nat) :
    center d z (n+1)=center d (z+pitch d) n := by
  simp only [center,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one];omega

theorem lower (d : Nat) (z : Int) (i : Nat) : z≤center d z i := by
  unfold center
  exact Int.le_add_of_nonneg_right (Int.mul_nonneg (Int.le_of_lt (positive d)) (by omega))

theorem shift (d : Nat) (z i : Int) : Pulse.base (z+pitch d) i=Pulse.base z i := by
  rw [Pulse.base,Pulse.base]
  apply decide_eq_decide.mpr
  unfold pitch
  omega

theorem atSlot (d : Nat) (z : Int) (b : Bool) (bs : Word) (i : Int) :
    install d z (b::bs) i=if i=z-2 then b else install d (z+pitch d) bs i := rfl

theorem left (d : Nat) (z : Int) (bs : Word) (i : Int) (l : i<z-2) :
    install d z bs i=Pulse.base z i := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih =>
    have := positive d
    rw [atSlot,if_neg (by omega),ih _ (by omega),shift]

theorem right (d : Nat) (z : Int) (bs : Word) (i : Int) (l : center d z bs.length-2<i) :
    install d z bs i=Pulse.base z i := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,step] at l
    have := lower d (z+pitch d) bs.length
    have := positive d
    rw [atSlot,if_neg (by omega),ih _ l,shift]

theorem ready (d : Nat) (z : Int) (bs : Word) : Ready (install d z bs) d z bs := by
  induction bs generalizing z with
  | nil => intro n b e;simp at e
  | cons c bs ih =>
    intro n b e i l r
    have s := tall d
    cases n with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at e
      subst c
      simp only [center,Int.natCast_zero,Int.mul_zero,Int.add_zero] at *
      rw [atSlot,Front.initial,Window.setAt,
        left _ _ _ i (by unfold pitch;omega),shift]
    | succ n =>
      rw [step] at l r ⊢
      have a := lower d (z+pitch d) n
      rw [atSlot,if_neg (by unfold pitch at *;omega)]
      exact ih _ n b (by simpa using e) i l r

theorem first {x : Row} {d : Nat} {z : Int} {b : Bool} {bs : Word} (h : Ready x d z (b::bs)) :
    near x d z b := by simpa [center] using h 0 b rfl

theorem rest {x : Row} {d : Nat} {z : Int} {b : Bool} {bs : Word} (h : Ready x d z (b::bs)) :
    Ready x d (z+pitch d) bs := by
  intro n v a
  rw [←step]
  exact h (n+1) v (by simpa using a)

theorem sizeBound (d k : Nat) (l : k≤d+1) : live d k≤maximum d := by
  unfold maximum live
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem timeBound (d k : Nat) (l : k≤d+1) (y : Bool) :
    date (live d k) y≤horizon d := by
  have a := sizeBound _ _ l
  have g := (sizes d k).1
  have e : boundary (live d k) y≤boundary (maximum d) true := by
    cases y <;> simp only [boundary,Bool.false_eq_true,↓reduceIte] <;> omega
  rcases Nat.eq_or_lt_of_le e with p|p
  · unfold date horizon;rw [p];exact Nat.le_refl _
  exact Nat.le_of_lt (strictly p)

variable {x : Row} {d k : Nat} {z : Int} {b y : Bool}

theorem inside (h : near x d z b) (l : k≤d+1) (i : Int)
    (a : Front.base z (boundary (live d k) y)-↑(depth (boundary (live d k) y))≤i)
    (c : i≤Front.base z (boundary (live d k) y)+1000*↑(live d k)+5) :
    run x (date (live d k) y) i=Front.row z b (boundary (live d k) y) i := by
  have t := timeBound d k l y
  have s := sizeBound d k l
  have e (j : Int) (v : z-↑(radius d)-1<j) (w : j≤z+↑(radius d)) :=
    h j (by omega) w
  apply Lanes.inside e
  all_goals
    unfold radius
    unfold Front.base at a c
    unfold date stamp at t ⊢
    unfold stamp depth at a
    unfold stamp at c
    omega

theorem displayed (h : near x d z b) (l : k≤d+1) (y : Bool) :
    Shows (run x (date (live d k) y)) z (live d k) (cold d k) y b := by
  have p := (sizes d k).2.2
  have t := ordinary z b _ _ (show cold d k≤2*live d k by omega) y
  have f := inside (y:=y) h l
  constructor
  · rw [f _ (by unfold phaseAt;omega) (by unfold phaseAt;omega)]
    exact t.phase
  · intro i a r q
    rw [f _ (by unfold zero;omega) (by unfold zero;omega)]
    exact t.pads i a r q
  · intro i a r q
    have v := Front.compare (brightFits a q)
    rw [f _ (by unfold bright site;omega) (by unfold bright site;omega)]
    exact t.active i a r q
  intro i a
  have v := Front.compare (darkFits (y:=y) (show i<2*live d k by omega))
  rw [f _ (by unfold dark site;omega) (by unfold dark site;omega)]
  exact t.cold i a

end Rule30.TrackSpool.Depth
