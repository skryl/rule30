import Rule30.TrackQuorumDuetBound

/-! The same path cannot give recurrent reports on a single
translated copy of a bounded input. Every late occurrence needs
activity near both causal extremes, on two adjacent rows. -/
namespace Rule30.TrackQuorum.Duet
open Rotor.Front.Pair.Compass
open Queue (panel)
open Pulse (Word)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

variable {p : CTS.Program} (f : Family p)

def occ (D : Nat → Row) (u : Nat) :=
  D u (site f u)=true ∧ D (u+1) (site f (u+1))=true

def Ceiling (p : CTS.Program) (D : Nat → Row) :=
  ∀u i,D u i=true → i≤Queue.stop p+u

theorem tick {D : Nat → Row} (c : Ceiling p D) (u : Nat)
    (a : D u (site f u)=true) : day f u ∨ day f (u+1) := by
  by_cases e : day f u
  · exact .inl e
  by_cases d : day f (u+1)
  · exact .inr d
  have h := c _ _ a
  rw [site,if_neg e,if_neg d] at h
  omega

theorem aligned {D : Nat → Row} (c : Ceiling p D) {u : Nat} (g : occ f D u) :
    day f (u+1) := by
  rcases tick f c u g.1 with h|h
  · rcases tick f c _ g.2 with a|a
    · exact a
    have := separated f h a (by omega)
    omega
  exact h

theorem left {D : Nat → Row} (c : Ceiling p D) {u : Nat} (g : occ f D u) :
    site f u≤ -(u:Int) := by
  have d := aligned f c g
  have a := c _ _ g.1
  have h : ¬day f u := by intro e;have := separated f e d (by omega);omega
  rw [site,if_neg h,if_pos d,westProbe] at a ⊢
  let w := f.tape (index (tag p (u+1)))
  let b := delta p w (candidate (tag p (u+1)))
  let L := Queue.start p w-u
  let R := Queue.stop p+u
  have z : L≤ -(u:Int) := by unfold L Queue.start;omega
  have pos : 0<R-L+1 := by unfold R Queue.stop;omega
  change L+b*(R-L+1)≤R at a
  change L+b*(R-L+1)≤_
  by_cases l : b≤0
  · have k := Int.mul_le_mul_of_nonneg_right l (Int.le_of_lt pos)
    rw [Int.zero_mul] at k
    omega
  have k := Int.mul_le_mul_of_nonneg_right (show 1≤b by omega) (Int.le_of_lt pos)
  rw [Int.one_mul] at k
  omega

theorem distance (p : CTS.Program) (k : Nat) :
    -((panel p).tap k)≤2*↑((panel p).P*2^k) := by
  let q := panel p
  have b := (q.e.bounds (q.i+k)).2
  rw [HeadContact.Train.spacing,Nat.pow_add 2 q.i,←Nat.mul_assoc q.e.period,
    show q.e.period*2^q.i=q.P from rfl] at b
  have g := (q.geometry k).2.1
  have h : q.source=(-2:Int) := rfl
  unfold Tally.Board.distance at g
  change -(q.tap k)≤2*↑(q.P*2^k)
  omega

theorem right {u : Nat} (d : day f u) :
    2^((tag p u).length+1)*(u-site f u)≤(u:Int) := by
  let z := tag p u
  let k := f.rank (index z)
  have a : (panel p).P*2^(5*z.length)≤u := Nat.le_trans (band f d.1).1 (Nat.le_of_eq d.2.symm)
  have h : k+2≤4*z.length := d.1
  have b : 2^(z.length+2)*((panel p).P*2^k)≤u := by
    rw [←Nat.mul_assoc,Nat.mul_comm _ (panel p).P,Nat.mul_assoc,←Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) a
  have q : 2^(z.length+1)*(2*↑((panel p).P*2^k))≤(u:Int) := by
    rw [←Int.mul_assoc,←Int.pow_succ]
    exact_mod_cast b
  rw [site,if_pos d,atEast,show (u:Int)-((panel p).tap (f.rank (index (tag p u)))+u)=
    -(panel p).tap k by unfold k z;omega]
  have v : 0≤(2:Int)^(z.length+1) := by exact_mod_cast (Nat.zero_le (2^(z.length+1)))
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (distance p k) v) q

theorem spread {D : Nat → Row} (c : Ceiling p D) {u : Nat} (g : occ f D u) :
    3*(u:Int)+1≤2*(site f (u+1)-site f u) := by
  have a := left f c g
  have b := right f (aligned f c g)
  have l : 2≤(2:Int)^((tag p (u+1)).length+1) := by
    have h : 2≤2^((tag p (u+1)).length+1) := Nat.one_lt_two_pow (by omega)
    exact_mod_cast h
  by_cases r : 0≤↑(u+1)-site f (u+1)
  · have := Int.mul_le_mul_of_nonneg_right l r
    omega
  omega

end Rule30.TrackQuorum.Duet
