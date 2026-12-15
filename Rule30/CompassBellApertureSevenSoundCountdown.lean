import Rule30.CompassBellApertureSevenSoundVoices

/-! After the actual first pass, one fixed wait per bracket.
The wait is the same for every population in that bracket.
A false candidate cannot encode any nonempty tape. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Population
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue renaming body → digit, append → concatenate, launch → ignite
open SparseTag.Strike (Bad)
open SparseTag.Strike renaming Gap → Difference
open SparseTag (Bits)
open Flare.Focus.Path (elapsed)

def stage (n k : Nat) := ignite (3*length n) (tape k)
def target (n d : Nat) := 2^(3*index n d)
def delay (n d : Nat) := target n d-stage n (top d)
def date (n d k : Nat) := stage n k+delay n d
def order (n k : Nat) := 3*length n+12*k+1
def site (n d : Nat) := 3*index n d+2
def entry (w : Bits) := ignite 0 (raw w)
def age (w : Bits) := stage w.length (number w)-entry w+delay w.length (bracket w)

theorem sizeBound (n k : Nat) : stage n k≤2^(3*length n+12*k+24) := by
  have e := (Rotor.Front.Pair.Compass.Queue.range (3*length n) (tape k)).2
  rw [limit,size,show 3*length n+3*(4*k+8)=3*length n+12*k+24 by omega] at e
  exact e

theorem powerBound (n d k : Nat) (l : k≤top d) :
    3*length n+12*k+24+2≤3*index n d := by
  unfold index commands
  unfold top at l
  omega

theorem room (n d k : Nat) (l : k≤top d) :
    4*stage n k≤target n d := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) (powerBound n d k l)
  rw [Nat.pow_add 2 _ 2,show 2^2=4 from rfl] at h
  have := sizeBound n k
  unfold target;omega

theorem finalDate (n d : Nat) : date n d (top d)=target n d := by
  have := room n d _ (Nat.le_refl _)
  unfold date delay;omega

theorem schedule (w : Bits) :
    age w=elapsed program (raw w) (length w.length)+delay w.length (bracket w) := by
  rw [elapsed,firstPass];rfl

theorem arrival (w : Bits) : entry w+age w=date w.length (bracket w) (number w) := by
  have l : length w.length≤trial w := by unfold trial index;omega
  have g := (Flare.Focus.Path.reaches (p:=program) (w:=raw w) (k:=length w.length)
    (fun i h => liveTo w i (by omega))).2
  rw [firstPass] at g
  rw [schedule,←Nat.add_assoc,entry,g];rfl

private theorem prefixGap {k : Nat} {x y : Bits} (h : Difference k (digit x) (digit y))
    (z : Bits) :
    Difference (3*z.length+k) (digit (z++x)) (digit (z++y)) := by
  rw [concatenate,concatenate,Nat.add_comm (digit z),Nat.add_comm (digit z)]
  exact (h.scale _).add _

private theorem leading (v : Bits) :
    Difference 1 (digit (A++v)) (digit D) := by
  rw [Difference,concatenate,show 3*A.length=12 from rfl]
  rw [show 2^12=2^(1+6)*32 from rfl,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  decide +kernel

private theorem distinct (k i : Nat) :
    Difference (12*k+1) (digit (tape (k+(i+1)))) (digit (tape k)) := by
  have h := prefixGap (leading (tape i)) (group k)
  rw [width,show 3*(4*k)=12*k by omega] at h
  rw [tape,tape,join,group,List.append_assoc,List.append_assoc]
  exact h

theorem apart (n k j : Nat) (l : k<j) :
    Difference (order n k) (stage n j) (stage n k) := by
  rw [stage,stage,formula,formula,order,Nat.add_assoc]
  rw [show j=k+(j-k-1+1) by omega]
  exact ((distinct k _).add 1).scale _

theorem small (n d k : Nat) (l : k≤top d) : order n k+6≤3*index n d := by
  have := powerBound n d k l
  unfold order;omega

theorem bad (n d k : Nat) (l : k<top d) :
    Bad (order n k) (date n d k) := by
  have g := (apart n k (top d) l).add (delay n d)
  change Difference _ (date n d (top d)) (date n d k) at g
  rw [finalDate] at g
  exact SparseTag.Strike.bad (Nat.pow_dvd_pow 2 (small n d k (Nat.le_of_lt l))) (.inr g)

theorem valuation (n d k : Nat) (l : k<top d) :
    ∃u,date n d k=2^(order n k)*u ∧ u%2=1 := by
  have a := (bad n d k l).bit
  obtain ⟨v,h⟩ : 2^(order n k)∣date n d k := by
    apply Nat.dvd_of_mod_eq_zero
    rw [←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ (order n k))),a,Nat.mod_self]
  rw [h,Nat.pow_succ,Nat.mul_mod_mul_left] at a
  exact ⟨v,h,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (a.trans (Nat.mul_one _).symm)⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Population
