import Rule30.ForwardLoomBarrierBound

/-! Any true mark on Posting occurs far enough after the
selected write for every live data tap to be on the east side of
the comparison cut, provided the launch is within the reserve. -/
namespace Rule30.SparseTag.Posting
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue (launch formula)
open Rotor.Front.Pair.Compass.Queue renaming body → digit
open Focus.Path (elapsed state)
open Offset (raw central)

variable (d m n : Nat) (b : Bool) {i : Nat}

theorem limit (h : Mark (state program (raw (d+1) m n b) i)) :
    launch 0 (raw (d+1) m n b)+age d (central (m+n))≤2^(3*i) ∧ 14≤i := by
  let w := raw (d+1) m n b
  let x := central (m+n)
  let j := Select.index (d+1) x
  have a : j+14≤i := by
    have g := (Offset.upper (d+1) m n b).2
    have e : Select.index (d+1) (central (m+n))=Select.index (d+1) (Offset.fields m n) :=
      (Offset.alignment (d+1) m n).1
    unfold j x
    rw [e]
    exact Nat.le_of_not_lt fun u => g i u h
  have u : w.length≤j := by
    have z := Select.lower (d+1) x
    unfold w j Select.index
    rw [Offset.length,←Offset.representative]
    exact Nat.le_trans z.1 (Nat.le_add_right ..)
  have g : launch 0 w≤2^(3*(j+7)) :=
    Nat.le_trans (Offset.bounds 0 w).1 (Nat.pow_le_pow_right (by decide) (by omega))
  have f : age d x≤2^(3*(j+7)) := by
    have t := (Offset.bounds (ready d x) (live x)).1
    rw [span] at t
    exact Nat.le_trans (Nat.le_add_left _ (launch 0 (Select.raw (d+1) x true)))
      (by rw [arrival];exact t)
  have p : 2^(3*(j+7)+1)≤2^(3*i) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ] at p
  change launch 0 w+age d x≤_ ∧ _
  omega

private theorem scaledDelay (P y z k : Nat) (h : 0<P) (a : y+2*k+3738≤z) :
    P*y+2*(P*k)+3738≤P*z := by
  have p := Nat.mul_le_mul_left P a
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm P 2] at p
  omega

private theorem difference (i E z u q : Nat) (h:E+z≤2^(3*i)) (l : 14≤i)
    (g:3*2^(3*i)+2*2^q≤E+u) : z+2*2^q+3738≤u := by
  have x : 3738≤2^(3*i) := Nat.le_trans (by decide : 3738≤2^12)
    (Nat.pow_le_pow_right (by decide) (by omega))
  omega

def lastAddress (i : Nat) (v : Bits) := 3*i+3*(v.length-1)+1

theorem rankFloor (i : Nat) (v : Bits) (h : v.head?=some true) :
    3*2^(3*i)+2*2^(lastAddress i v)≤launch (3*i) v := by
  cases v with
  | nil => cases h
  | cons b v =>
    have a : 2^(3*v.length)≤2*digit v+1 := by
      clear h
      induction v with
      | nil => decide
      | cons u v ih =>
        rw [List.length_cons,Nat.mul_succ,Nat.pow_add,show 2^3=8 from rfl,digit]
        omega
    have f : 3+4*2^(3*v.length)≤digit (b::v)+1 := by
      rw [digit,show b=true from Option.some.inj h]
      simp;omega
    have g := Nat.mul_le_mul_left (2^(3*i)) f
    rw [Nat.mul_add,Nat.mul_comm _ 3,Nat.mul_left_comm _ 4,←Nat.pow_add] at g
    rw [formula,lastAddress,List.length_cons,Nat.add_sub_cancel,Nat.pow_succ]
    omega

theorem ahead (h : Mark (state program (raw (d+1) m n b) i))
    (a : Focus.Path.live program (raw (d+1) m n b) i) :
    let c := clock d m n b
    let w := raw (d+1) m n b
    let t := Record.stamp w i
    let q := lastAddress i (state program w i).tape
    (station d m n).ticks+2*(c.P*2^q)+3738≤t := by
  let c := clock d m n b
  let w := raw (d+1) m n b
  obtain ⟨u,v⟩ := limit d m n b h
  have f := (Focus.Path.reaches a).2
  have g := rankFloor i (state program (raw (d+1) m n b) i).tape h.2
  rw [←f] at g
  have bnd := difference i _ _ _ _ u v g
  dsimp only
  change (clock d m n b).P*age d (central (m+n))+2*(_*2^_)+3738≤_
  rw [(trace d m n b).time]
  exact scaledDelay c.P _ _ _ c.positive bnd

end Rule30.SparseTag.Posting
