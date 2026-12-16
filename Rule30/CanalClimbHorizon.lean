import Rule30.CanalClimbSupply
import Rule30.WatchHeadCanalReturn

/-! How long can one installation keep making complete links?
A finite patch cannot keep the last exact station moving faster than
one site per tick into a periodic eastern exterior. -/
namespace Rule30.CanalClimb
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

/-- The period need not be minimal. The first site of the tail is r. -/
def East (x : Row) (r : Int) (p : Nat) := 0 < p ∧ ∀ i ≥ r, x (i+↑p) = x i

variable {x : Row} {r b d : Int} {p q t n u : Nat}

theorem East.later (e : East x r p) (t : Nat) : East (run x t) (r+↑t) p := by
  induction t with
  | zero => simpa only [run, Int.natCast_zero, Int.add_zero]
  | succ t ih =>
    refine ⟨e.1, fun i l => ?_⟩
    rw [run, step, step, show i+↑p-1=i-1+↑p by omega,
      show i+↑p+1=i+1+↑p by omega, ih.2 (i-1) (by omega),
      ih.2 i (by omega), ih.2 (i+1) (by omega)]

/-- A band of p comparisons suffices. Neither side has to be
in its least period, and there is no assumption left of the band. -/
theorem East.repeat (e : East x r p)
    (w : ∀ i : Int, r+↑q ≤ i → i ≤ b → x i = x (i-↑q))
    (h : r+↑p+↑q ≤ b+1) : ∀ i : Int, r+↑q ≤ i → x i = x (i-↑q) := by
  have f : ∀ k : Nat, ∀ i : Int, r+↑q ≤ i → i ≤ b+↑k → x i = x (i-↑q) := by
    intro k
    induction k with
    | zero => exact fun i a c => w i a (by omega)
    | succ k ih =>
      intro i a c
      by_cases s : i ≤ b
      · exact w i a s
      have hp := e.1
      have left := e.2 (i-↑p) (by omega)
      have right := e.2 (i-↑p-↑q) (by omega)
      rw [show i-↑p+↑p = i by omega] at left
      rw [show i-↑p-↑q+↑p=i-↑q by omega] at right
      exact left.trans ((ih _ (by omega) (by omega)).trans right.symm)
  exact fun i a => f (i-b).toNat i a (by omega)

theorem East.join (e : East x r p) (w : Lower x b u)
    (h : r+↑p+532 ≤ b) : Lower x (b+41) (u+12) := by
  have same : ∀ i : Int, i≤b → x i = x (i-533) := by
    intro i s
    let k := (b-i).toNat
    have a : i=b-↑k := by unfold k; omega
    rw [a, show b-↑k-533=b-↑(k+533:Nat) by omega, w, w, ground, ground,
      field, field, periodic]
  have g := e.repeat (q:=533) (b:=b) (fun i _ s => same i s) (by omega)
  intro i
  let j := b+41-↑i
  have a : x j=x (j-533) := by
    by_cases c : j≤b
    · exact same j c
    exact g j (by omega)
  change x j=_
  rw [a,show j-533=b-↑(41*12+i:Nat) by unfold j;omega,w,Return.offset]

/-- This bound applies even when the transmitter changes station or
phase on every tick. Only a visible defect in the next link matters. -/
theorem East.limit (e : East x r p) (f : Face (run x t) b u) :
    b < r+↑t+↑p+532 := by
  by_cases h : b < r+↑t+↑p+532
  · exact h
  exact False.elim <| f.2.2 ((e.later t).join f.1 (by omega))

theorem Installed.budget (a : Installed x d n) (e : East x r p) :
    d+107*↑n < r+↑p+532 := by
  have h := e.limit (face (i:=0) a (by decide))
  omega

theorem East.finite (e : East x r p) (d : Int) :
    ∃ m : Nat, ∀ n ≥ m, ¬Installed x d n := by
  refine ⟨(r+↑p+532-d).toNat, ?_⟩
  intro n h a
  have := a.budget e
  omega

end Rule30.CanalClimb
