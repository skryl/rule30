import Rule30.TrackQuorumDuetTape

/-! For any finite controller and fixed entry label, the
unshifted Twin Queue words with second counter zero form a Family. -/
namespace Rule30.TrackQuorum.Duet
open Rotor.Front.Pair.Compass
open Pulse (Word)
open DoubleRelay.Bobbin
open Weave.Counter (Program)
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000

theorem diverge (p : CTS.Program) (z v w : Word) :
    Rightmost (row p (z++true::v)) (row p (z++false::w))
      ((Queue.panel p).tap (3*z.length+1)) := by
  obtain ⟨d,a,b,t⟩ := TrackQuorum.mark p z
    (u:=true::v) (v:=false::w) (by simp)
  have g : d=1 := by
    by_cases k : d=1
    · exact k
    have y := TrackQuorum.age z (u:=true::v) (d:=1) (m:=3+4*Queue.body v)
      (by simp [Queue.body];omega)
    have n := TrackQuorum.age z (u:=false::w) (d:=1) (m:=2+4*Queue.body w)
      (by simp [Queue.body];omega)
    have u := t.2 _ ((Queue.panel p).decreasing
      (show 3*z.length+1<3*z.length+d by omega))
    simp only [Queue.encoded,Queue.install,Queue.Panel.deck,y,n,(Queue.panel p).stride,
      decide_eq_true (show (3+4*Queue.body v)%2=1 by omega),
      decide_eq_false (show ¬(2+4*Queue.body w)%2=1 by omega),Bool.xor_true,Bool.xor_false] at u
    exact False.elim ((Bool.not_eq_self _).mp u)
  subst d
  exact t

variable {n : Nat} (p : Program (Fin n)) (q : Fin n)

def tape (i : Nat) := Track.Twin.input p ⟨q,i,0⟩
def rank (i : Nat) := 24*(blockStart p q i).length+1

theorem gap {a b : Nat} (h : a<b) (d m : Nat) (z : 0<m) :
    (2*(2^a+1)+1+1)*(d+20*m)<(2*(2^b+1)+1+1)*(d+16*m) := by
  have v : 2^a*2≤2^b := by
    rw [←Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) h
  have t := Nat.mul_le_mul_right (d+16*m)
    (show 2*(2^a*2+1)+1+1≤2*(2^b+1)+1+1 by omega)
  apply Nat.lt_of_lt_of_le _ t
  have x := Nat.le_mul_of_pos_left m (Nat.two_pow_pos a)
  rw [show 2*(2^a+1)+1+1=2*2^a+4 by omega,
    show 2*(2^a*2+1)+1+1=4*2^a+4 by omega]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm (2^a) 20,
    Nat.mul_left_comm (2^a) 16]
  omega

theorem growing (i j : Nat) (l : i<j) : (tape p q i).length<(tape p q j).length := by
  let a := Track.Twin.symbols n
  let c := Track.Twin.controller p
  have u := a.literal_bound c (Track.Twin.compact ⟨q,i,0⟩)
  have v := a.literal_lower c (Track.Twin.compact ⟨q,j,0⟩)
  rw [Track.Twin.compact_length,Nat.pow_zero] at u v
  exact Nat.lt_of_le_of_lt u (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (gap l (a.size c) a.B (Nat.lt_of_lt_of_le (by decide) a.base)) (by decide)) v)

theorem onset (i j : Nat) (l : i<j) :
    Rightmost (row (Track.Twin.source p) (tape p q i))
      (row (Track.Twin.source p) (tape p q j))
      ((Queue.panel (Track.Twin.source p)).tap (rank p q i)) := by
  obtain ⟨v,e⟩ := bankPrefix p q i i (Nat.le_refl _)
  obtain ⟨w,g⟩ := bankPrefix p q i j (Nat.le_of_lt l)
  rw [decide_eq_false (Nat.lt_irrefl _)] at e
  rw [decide_eq_true l] at g
  rw [tape,tape,Track.Twin.input,Track.Twin.input,e,g,joined,joined,rank,
    show 24*(blockStart p q i).length=3*(Weave.input (blockStart p q i)).length by
      rw [Weave.length];omega]
  exact diverge _ _ _ _

def family : Family (Track.Twin.source p) where
  tape := tape p q
  rank := rank p q
  length := growing p q
  apart := onset p q

end Rule30.TrackQuorum.Duet
