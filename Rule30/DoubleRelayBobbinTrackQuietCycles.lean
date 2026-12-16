import Rule30.DoubleRelayBobbinTrackQuietPort
import Rule30.DoubleRelayBobbinTrackQuietBeamLock

/-! Joining a western gate does not suppress the circulating 0110
trains. The two new boundary rays needed for their orientation each
cost at most one period doubling. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Port
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Solo
set_option Elab.async false

def Loop (x : Row) (a : Int) (d : Nat) := ∀i≥a, Ruler.frame x d i=x i

variable {x : Row} {a : Int} {d : Nat}

theorem Loop.twice (h : Loop x a d) : Loop x (a-1) (d*2) := by
  intro i hi
  rw [Nat.mul_two,Ruler.add]
  have u (j : Int) (g : i<j) : Ruler.frame x d j=x j := h _ (by omega)
  by_cases e : Ruler.frame x d i=x i
  · exact (Ruler.same (a:=i) (fun j hj => by
      rcases (show i=j ∨ i<j by omega) with rfl|l
      · exact e
      exact u _ l) d i (Int.le_refl _)).trans e
  have f := (Ruler.front (x:=Ruler.frame x d) (y:=x) (j:=i) ⟨e,u⟩ d).1
  exact (show ∀u v w : Bool,u≠v → v≠w → u=w by decide) _ _ _ f e

theorem Loop.at_time (h : Loop x a d) (s r : Nat) (i : Int) (g : a+↑s≤i) :
    run x (s+d*r) (i+↑(d*r))=run x s i := by
  have f : Ruler.frame x (s+d*r) (i-↑s)=Ruler.frame x s (i-↑s) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ,show s+(d*r+d)=d+(s+d*r) by omega,Ruler.add,
        Ruler.same h _ _ (by omega),ih]
  rwa [Ruler.frame,Ruler.frame,Int.sub_add_cancel,show i-↑s+↑(s+d*r)=i+↑(d*r) by omega] at f

theorem Loop.repeat_packet (h : Loop x a d) (s r : Nat) (i : Int) (g : a+↑s+2≤i)
    (v : Bool) (e : Beam.Packet x s i v) : Beam.Packet x (s+d*r) (i+↑(d*r)) v := by
  have f (m : Nat) (z : Int) (l : ↑m-2≤z) :
      run x (s+d*r+m) (i+↑(d*r)+z)=run x (s+m) (i+z) := by
    rw [Nat.add_right_comm,Int.add_right_comm]
    exact h.at_time _ _ _ (by omega)
  have q0 := f 0 0 (by decide)
  have q1 := f 0 1 (by decide)
  have q2 := f 0 (-1) (by decide)
  have q3 := f 0 (-2) (by decide)
  have q4 := f 1 1 (by decide)
  have q5 := f 2 1 (by decide)
  have q6 := f 3 1 (by decide)
  have q7 := f 3 2 (by decide)
  simp only [Int.add_zero,Nat.add_zero,Int.add_neg_eq_sub] at q0 q1 q2 q3
  simpa only [Beam.Packet,Beam.Bend,Beam.Across,Beam.Down,q0,q1,q2,q3,q4,q5,q6,q7] using e

theorem Loop.channels (h : Loop x a d) {s m : Nat} {i : Int} (g : a+↑s+2≤i) :
    Locked x s i m d ↔ Beam.Train x s i m := by
  refine ⟨past,?_⟩
  rintro ⟨j,l,v,f⟩
  refine ⟨j,l,v,fun r q hq => ?_⟩
  rw [Nat.add_right_comm,Int.add_right_comm]
  exact h.repeat_packet _ _ _ (by omega) v (f q hq)

variable (w : Word) (k t n : Nat)

theorem cycle : Loop (put w k t n) (Gate.entry t n) (2^(k+2)) := by
  intro i g
  let j := i-shift k t n
  have u : clock.tap (k+1)≤j := by unfold j shift;omega
  have e (s : Nat) : Ruler.frame (put w k t n) s i=clock.row (age 0 w+s) j := by
    rw [Ruler.frame,clock.add,show clock.P=1 from rfl,Nat.one_mul,
      show i+↑s=j+↑s+shift k t n by unfold j;omega,unchanged _ _ _ _ _ _ (by unfold position;omega)]
    rfl
  have d := clock.periodic (age 0 w) (k+2) 1 j
    (Int.lt_of_lt_of_le (clock.decrease (k+1)) u)
  rw [Nat.mul_one] at d
  have v := e 0
  rw [Ruler.origin,Nat.add_zero] at v
  exact (e _).trans (d.trans v.symm)

theorem circuit : Loop (put w k t n) (Gate.entry t n-2) (2^(k+4)) := by
  rw [Nat.pow_succ,Nat.pow_succ 2 (k+2),show Gate.entry t n-2=Gate.entry t n-1-1 by omega]
  exact (cycle w k t n).twice.twice

variable (p : CTS.Program) (r : Nat → Nat)

theorem train {j m : Nat} (l : j≤k) (g : 4*m+6≤j) :
    let s := tick p w.length (board w) r j
    let a := position j s+shift k t n
    Locked (put w k t n) s a m (2^(k+4)) ↔ (line p w j).headD false=true := by
  let s := tick p w.length (board w) r j
  have u : position k s≤position j s := by
    unfold position
    rcases Nat.eq_or_lt_of_le l with rfl|lt
    · omega
    have := clock.decreasing (show j+1<k+1 by omega)
    omega
  have d : Beam (put w k t n) s (position j s+shift k t n) (signal p w.length (board w) r j)
      (j+2) := by
    refine ⟨unchanged w k t n _ _ u,fun i a b => ?_⟩
    have v := unchanged w k t n s (i-shift k t n) (by omega)
    rw [Int.sub_add_cancel] at v
    exact v.trans ((beam p w r j).2 _ (by unfold s at *;omega) (by unfold s at *;omega))
  dsimp only [s] at d ⊢
  rw [(circuit w k t n).channels (by
      change Gate.entry t n-2+↑s+2≤position j s+shift k t n
      unfold position shift at *
      omega),d.train m (by omega),retry_bits]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Port
