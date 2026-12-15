import Rule30.WatchHeadCanalDiagonalTime
import Rule30.CompassQueueBinaryPath

/-! A full Canal strip cannot stay within a fixed distance of the
moving Binary head throughout unbounded productive commands. Each
fixed gap leaves two earlier Canal rays beside a deeper reversing tap.
This is a continuous requirement, not a constraint just at launches. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Escort
open Fast (Clock)
open Compass.Pulse (Word)
open Ruler (frame)
open Frontier.Diagonal (bit Track)

variable (c : Clock)

/-- All sites through the head minus a chosen gap agree with one
ordinary Canal background. p fixes the spatial and temporal phase. -/
def Along (k gap : Nat) (p : Int) (t : Nat) :=
  ∀ i≤c.tap (k+1)+↑t-↑gap, run c.x t i=bit (p+i-41*↑t)

theorem deeper (j d : Nat) : c.tap (j+d)+↑d≤c.tap j := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := c.decrease (j+d)
    rw [←Nat.add_assoc j d]
    omega

variable {c} {k gap A B : Nat} {p : Int}

theorem pair (h : ∀ t,A≤t → t≤B → Along c k gap p t) :
    Track c.x (c.tap (k+1+gap)) (p+c.tap (k+1+gap)) A B := by
  intro t l r
  have d := deeper c (k+1) gap
  let j := c.tap (k+1+gap)
  change frame c.x t (j-2)=bit (p+j+ -40*↑t-2*1) ∧
    frame c.x t (j-1)=bit (p+j+ -40*↑t-1)
  unfold j
  rw [frame,frame,h t l r _ (by omega),h t l r _ (by omega)]
  constructor <;> congr 1 <;> omega

theorem limit (h : ∀ t,A≤t → t≤B → Along c k gap p t) :
    B<A+c.P*2^(k+1+gap)+22 :=
  Frontier.Diagonal.tap c _ (pair h)


theorem writeTime (c : Clock) (q : CTS.Program) (k gap : Nat) (w : Word)
    (u : Binary.emit q k true≠[]) (l : gap+4≤w.length) :
    c.P*2^(k+1+gap)+23 ≤ c.P*Binary.cost q k true w := by
  have pos : 0<Binary.body (Binary.emit q k true) := by
    cases e : Binary.emit q k true with
    | nil => contradiction
    | cons b v => rw [Binary.body];omega
  have f : 2^(k+1+gap)*16≤2^(k+1+w.length) := by
    rw [show (16:Nat)=2^4 by decide,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have g := Nat.le_mul_of_pos_right (2^(k+1+w.length)*2) pos
  have a := Nat.mul_le_mul_left c.P
    (show 2^(k+1+gap)*32≤Binary.cost q k true w by unfold Binary.cost;omega)
  rw [←Nat.mul_assoc] at a
  have x := Nat.mul_pos c.positive (Nat.two_pow_pos (k+1+gap))
  omega

open Flare.Focus.Path (live state)
open Flare.Focus (cfg)
variable {q : CTS.Program} {w z : Word}

theorem elapsedWrite (e : c.E=Binary.age 0 z) (v : Flare.Focus.Path.live q z k)
    (s : Flare.Focus.Path.state q z k=cfg q (3*k) (true::w)) :
    Binary.elapsed q z (k+1)=Binary.elapsed q z k+Binary.cost q k true w := by
  have a := (Binary.reaches e v).2.1
  rw [s] at a
  change c.E+Binary.elapsed q z k=Binary.age k (true::w) at a
  have b : Flare.Focus.Path.live q z (k+1) := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (show i≤k by omega) with g|rfl
    · exact v i g
    rw [s]
    exact fun h => List.cons_ne_nil _ _ h
  have y := (Binary.reaches e b).2.1
  rw [Flare.Focus.Path.successor,s,Flare.Focus.step] at y
  change c.E+Binary.elapsed q z (k+1)=Binary.age (k+1) (w++Binary.emit q k true) at y
  rw [←(Binary.crossed ..).2,←a] at y
  omega

/-- Along every sufficiently long productive command there is a
tick before the next genuine command when the gap is too large.
The offset p may even be chosen separately for each command. -/
theorem interrupted (e : c.E=Binary.age 0 z) (v : Flare.Focus.Path.live q z k)
    (s : Flare.Focus.Path.state q z k=cfg q (3*k) (true::w))
    (u : Binary.emit q k true≠[]) (l : gap+4≤w.length) (p : Int) :
    ∃ t,c.P*Binary.elapsed q z k≤t ∧ t<c.P*Binary.elapsed q z (k+1) ∧
      ¬Along c k gap p t := by
  have d := writeTime c q k gap w u l
  rw [elapsedWrite e v s,Nat.mul_add]
  apply Classical.byContradiction
  intro h
  let A := c.P*Binary.elapsed q z k
  have bnd : ∀ t,A≤t → t≤A+c.P*2^(k+1+gap)+22 → Along c k gap p t := by
    intro t g j
    exact Classical.byContradiction fun f => h ⟨t,g,by unfold A at j;omega,f⟩
  exact Nat.lt_irrefl _ (limit bnd)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Escort
