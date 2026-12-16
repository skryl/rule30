import Rule30.DoubleRelayBobbinTrackRetryTick

/-! The actual contact recursion carries only physical coordinates.
The pair descriptions below are used to prove its timing and motion. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Tick
open Rail.Seek (Memory Output)
set_option Elab.async false

abbrev World := Nat → Row

structure Contact where
  date : Nat
  site : Int
  deriving DecidableEq, Repr

def advance (q : Contact) (a : Action) : Contact :=
  ⟨a.date,q.site+↑a.date-↑q.date-↑a.hold.toNat⟩

variable (p : CTS.Program) (Y : World)

def point : Nat → Contact
  | 0 => ⟨initial p,↑(initial p)⟩
  | j+1 => let q := point j; advance q (react p q.date (Y q.date q.site))

def action (j : Nat) :=
  let q := point p Y j
  react p q.date (Y q.date q.site)

def report (t : Nat) := ∃j,t=(point p Y j).date ∧ (action p Y j).report=some none

theorem follow (j : Nat) :
    point p Y (j+1)=advance (point p Y j) (action p Y j) := rfl

structure Round where
  m : Nat
  u : Memory

def reserve (t : Nat) (u : Memory) : Round := ⟨width p t u,u⟩
def first (s : Round) := early p s.m s.u
def ray (k t : Nat) := Y t ((↑t:Int)-↑k)
def x (k : Nat) (s : Round) := ray Y k (first p s)
def second (k : Nat) (s : Round) := late p s.m s.u (x p Y k s)
def y (k : Nat) (s : Round) := ray Y k (second p Y k s)
def output (k : Nat) (s : Round) := Rail.Seek.Hold.accept p s.u (x p Y k s) (y p Y k s)

def round : Nat → Round
  | 0 => reserve p 0 ⟨0,none⟩
  | k+1 => let s := round k; reserve p (second p Y k s) (output p Y k s).2

local notation "S" => round p Y
local notation "A" => first p
local notation "B" => second p Y

theorem valid (k : Nat) : Fits p (S k).m (S k).u := by
  cases k <;> exact fits p _ _

theorem order (k : Nat) :
    A (S k)<B k (S k) ∧ B k (S k)<A (S (k+1)) :=
  ⟨ordered (valid p Y k) _,later p _ _⟩

theorem first_action (k : Nat)
    (h : point p Y (2*k)=⟨A (S k),↑(A (S k))-↑k⟩) :
    action p Y (2*k)=⟨B k (S k),false,none⟩ := by
  rw [action,h]
  exact respond (valid p Y k) _

theorem second_action (k : Nat)
    (h : point p Y (2*k+1)=⟨B k (S k),↑(B k (S k))-↑k⟩) :
    action p Y (2*k+1)=⟨A (S (k+1)),true,(output p Y k (S k)).1⟩ := by
  rw [action,h]
  exact commit (valid p Y k) (x p Y k (S k)) (y p Y k (S k))

theorem pair (k : Nat) :
    point p Y (2*k)=⟨A (S k),↑(A (S k))-↑k⟩ ∧
    point p Y (2*k+1)=⟨B k (S k),↑(B k (S k))-↑k⟩ := by
  have a : point p Y (2*k)=⟨A (S k),↑(A (S k))-↑k⟩ := by
    induction k with
    | zero =>
      rw [Nat.mul_zero,point,Int.natCast_zero,Int.sub_zero];rfl
    | succ k ih =>
      have b : point p Y (2*k+1)=⟨B k (S k),↑(B k (S k))-↑k⟩ := by
        rw [follow,first_action p Y k ih,ih]
        simp [advance];omega
      rw [Nat.mul_succ,follow p Y (2*k+1),second_action p Y k b,b]
      simp [advance];omega
  refine ⟨a,?_⟩
  rw [follow,first_action p Y k a,a]
  simp [advance];omega

theorem forward (j : Nat) : (point p Y j).date<(point p Y (j+1)).date := by
  obtain ⟨k,h⟩ : ∃k,j=2*k ∨ j=2*k+1 := ⟨j/2,by omega⟩
  obtain ⟨a,b⟩ := pair p Y k
  rcases h with rfl|rfl
  · rw [a,b];exact (order p Y k).1
  rw [b,show 2*k+1+1=2*(k+1) by omega,(pair p Y (k+1)).1]
  exact (order p Y k).2

theorem movement (j : Nat) :
    let v := point p Y j
    let u := point p Y (j+1)
    v.date<u.date ∧ u.site=v.site+↑(u.date-v.date:Nat)-↑(action p Y j).hold.toNat := by
  have l := forward p Y j
  dsimp only
  refine ⟨l,?_⟩
  rw [follow] at l ⊢
  simp only [advance] at l ⊢
  omega

end Rule30.DoubleRelay.Bobbin.Track.Retry.Tick
