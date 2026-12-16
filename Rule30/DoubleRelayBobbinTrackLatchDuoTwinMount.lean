import Rule30.DoubleRelayBobbinTrackLatchDuoTwinStation

/-! Direct finite headers, and a strict-past mount that admits d
through an unmodified physical half-line. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (short)
open Center.Reverse renaming word → wrd
set_option Elab.async false
open Quick.Seven.Library.Steer.Back (repair restore)

def raw (A : Int) (a b c d : Bool) : Row := fun j =>
  if j<A then bit (122+(j-A)) else (header a b c d).testBit (j-A).toNat

theorem bounded (a b c d : Bool) : header a b c d<2^14 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem high (a b c d : Bool) : (header a b c d).testBit 13=d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem equal_below (a b c d : Bool) : header a b c d%2^13=header a b c false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem packed {x : Row} {A : Int} {a b c d : Bool}
    (r : ∀j≤A+42,x j=raw A a b c d j) : Loaded x A a b c d := by
  constructor
  · intro j h
    rw [r _ (by omega),raw,if_pos h]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases s : i<43
  · rw [word_bit _ _ s,r _ (by omega),raw,if_neg (by omega),
      show (A+↑i-A).toNat=i by omega]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt s))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bounded a b c d)
      (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem direct (A : Int) (a b c d : Bool) : Loaded (raw A a b c d) A a b c d :=
  packed (fun _ _ => rfl)

theorem finite (A : Int) (a b c d : Bool) (j : Int) (h : A+13<j) :
    raw A a b c d j=false := by
  rw [raw,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow
    (Nat.lt_of_lt_of_le (bounded a b c d) (Nat.pow_le_pow_right (by decide) (by omega)))

variable (x : Row) (t : Nat) (A : Int) (a b c : Bool)

def west := Quiet.Dock.west t (Beam.past x t (A+13)) (A+12) (raw A a b c false)
def mount : Row := fun j => if j<A+13-↑t then west x t A a b c j else x j
def target : Row := fun j => if j<A+13 then raw A a b c false j else run x t j

theorem common {y : Row} (q : Beam.past x t (A+13)=Beam.past y t (A+13))
    (j : Int) (l : j<A+13-↑t) :
    mount x t A a b c j=mount y t A a b c j := by
  rw [mount,mount,if_pos l,if_pos l,west,west,q]

theorem keep (s : Nat) (j : Int) (l : A+13-↑t+↑s≤j) :
    run (mount x t A a b c) s j=run x s j :=
  light_cone (fun _ q _ => if_neg (by omega))

theorem at_gate : run (mount x t A a b c) t=target x t A a b c := by
  obtain ⟨h,g⟩ := restore (x:=x) (t:=t) (r:=A+12) (y:=target x t A a b c)
    (fun j l=>if_neg (by omega))
  have e : mount x t A a b c=repair x t (A+12) (target x t A a b c) := by
    funext j
    rw [mount]
    split
    next l =>
      apply Quiet.Dock.solve
      · intro u p
        change _=run (repair x t (A+12) (target x t A a b c)) t u
        rw [h,target,if_pos (by omega)]
      · intro s
        dsimp only [Beam.past]
        rw [show A+12+1=A+13 by omega]
        exact Prod.ext (g s.val (by omega) (A+13-↑t+↑s.val) (by omega)).symm
          (g s.val (by omega) (A+13-↑t+↑s.val+1) (by omega)).symm
      omega
    next l => exact (g 0 (by omega) _ (by omega)).symm
  rw [e,h]

variable {x t A} {d : Bool} {r : Nat}

theorem loaded (h : Quiet.Beam x t (A+13) d r) (z : 29≤r) :
    Loaded (run (mount x t A a b c) t) A a b c d := by
  rw [at_gate]
  apply packed
  intro j l
  rw [target]
  rcases Int.lt_trichotomy j (A+13) with e|rfl|e
  · rw [if_pos e,raw,raw]
    by_cases u : j<A
    · rw [if_pos u,if_pos u]
    rw [if_neg u,if_neg u,←equal_below a b c d,Nat.testBit_mod_two_pow,
      decide_eq_true (by omega),Bool.true_and]
  · rw [if_neg (by omega),h.1,raw,if_neg (by omega),
      show (A+13-A).toNat=13 by omega,high]
  rw [if_neg (by omega),h.2 _ e (by omega),finite _ _ _ _ _ _ e]

end Rule30.DoubleRelay.Bobbin.Track.Latch.Duo.Twin
