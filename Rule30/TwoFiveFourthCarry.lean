import Rule30.TwoFiveFourthDigit

/-!
The unmodified upper gates already form a borrow transducer.
Packets 2 and 4 exchange on a zero and both become 3 on a one.
Packet 3 persists. The fourth cell on each ray is exactly the
updated digit, including both borrow phases and hold.
-/
namespace Rule30.Two.Feedback.Five.Fourth.Carry
open Recurrent Control
open PairLatch (value terminal exact_borrow)
open Tandem (take subtract)
set_option Elab.async false

def launch (p b : Bool) : State := if b then (if p then 4 else 2) else 3
def index (p b : Bool) : State := if b then (if p then 3 else 1) else 4

theorem enter (p b : Bool) : launch p b=packetCode 2 (index p b) :=
  by decide +revert +kernel

theorem pass (p b d : Bool) :
    (raw 2 d).action (launch p b)=launch (!p) (take d b) :=
  by decide +revert +kernel

theorem toggle (p b d : Bool) :
    let r := flags 2 (index p b)
    (d ^^ r.a ^^ r.b ^^ r.c ^^ r.d)=(d ^^ b) := by decide +revert +kernel

def gates : List Bool → Device
  | [] => Device.skip
  | d::w => (raw 2 d).seq (gates w)

def samples (x : Row) (f : Row → Bool) : Nat → List Bool
  | 0 => []
  | i+1 => f x::samples (frame x 5) f i

def opened (x : Row) := samples x (source 2)
def written (x : Row) := samples x (read 2 3)

theorem cost (w : List Bool) : (gates w).cost=5*w.length := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [gates,Device.cost_seq,Fourth.cost,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem action (w : List Bool) (p b : Bool) :
    (gates w).action (launch p b)=
      launch (p ^^ decide (w.length%2=1)) (terminal w b) := by
  induction w generalizing p b with
  | nil => cases p <;> rfl
  | cons d w ih =>
    rw [gates,Device.apply_seq,pass,ih,List.length_cons,terminal]
    have e : ((!p) ^^ decide (w.length%2=1))=(p ^^ decide ((w.length+1)%2=1)) := by
      by_cases h : w.length%2=1
      · rw [decide_eq_true h,decide_eq_false (by omega)]
        cases p <;> rfl
      rw [decide_eq_false h,decide_eq_true (by omega)]
      cases p <;> rfl
    rw [e]
    rfl

variable {p b d : Bool} {w : List Bool} {x y : Row}

theorem even (e : w.length%2=0) (b : Bool) :
    (gates w).action (launch false b)=launch false (terminal w b) := by
  rw [action,e]
  rfl

theorem wire (h : (raw 2 d).Live x y (launch p b)) :
    source 2 x=d ∧ read 2 3 x=(d ^^ b) := by
  rw [enter] at h
  obtain ⟨a,k,r,s,t⟩ := digit h
  rw [t,s,r,k,toggle]
  exact ⟨a,rfl⟩

theorem words (h : (gates w).Live x y (launch p b)) :
    opened x w.length=w ∧ written x w.length=subtract w b := by
  induction w generalizing x p b with
  | nil => exact ⟨rfl,rfl⟩
  | cons d w ih =>
    rw [gates] at h
    obtain ⟨a,k⟩ := Device.Live.split h
    rw [pass,Fourth.cost] at k
    obtain ⟨u,v⟩ := ih k
    obtain ⟨e,t⟩ := wire a
    rw [opened,written,List.length_cons,samples,samples,e,t,subtract]
    exact ⟨congrArg (d::·) u,congrArg ((d ^^ b)::·) v⟩

theorem measured (h : (gates w).Live x y (launch p b)) :
    let r := written x w.length
    value r+b.toNat=value w+2^w.length*(b && decide (value w=0)).toNat := by
  rw [(words h).2,←exact_borrow]
  exact Tandem.balance _ _

end Rule30.Two.Feedback.Five.Fourth.Carry
