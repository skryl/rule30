import Rule30.TwoRenewBinaryWire

/-!
A scan consumes one independent mutable bit per binary place.
The balance equation counts both possible carry directions.
-/
namespace Rule30.Two.Renewal.Binary
open Feedback.Five Feedback Recurrent Control

abbrev Word := List Bool

def number : Word → Nat
  | [] => 0
  | d::w => d.toNat+2*number w

def serial : Word → Device
  | [] => Device.skip
  | d::w => (gate false d).seq (serial w)

def last : Word → Mode → Mode
  | [],m => m
  | d::w,m => last w (advance d m)

def credit (m : Mode) := decide (m=.inc)
def debt (m : Mode) := decide (m=.dec)

def opened (x : Row) : Nat → Nat
  | 0 => 0
  | n+1 => (x (-1)).toNat+2*opened (frame x 7) n

def closed (x : Row) : Nat → Nat
  | 0 => 0
  | n+1 => (run x 4 1).toNat+2*closed (frame x 7) n

theorem cost (w : Word) : (serial w).cost=7*w.length := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [serial,Device.cost_seq,ih,show (gate false d).cost=7 by rfl,List.length_cons]
    omega

theorem act (w : Word) (m : Mode) : (serial w).action (label m)=label (last w m) := by
  induction w generalizing m with
  | nil => rfl
  | cons d w ih => rw [serial,Device.apply_seq,high_step,ih,last]

theorem last_append (u v : Word) (m : Mode) :
    last (u++v) m=last v (last u m) := by
  induction u generalizing m with
  | nil => rfl
  | cons d u ih => rw [List.cons_append,last,last,ih]

theorem number_append (u v : Word) :
    number (u++v)=number u+2^u.length*number v := by
  induction u with
  | nil => simp [number]
  | cons d u ih =>
    rw [List.cons_append,number,number,ih,List.length_cons,Nat.pow_succ,
      Nat.mul_right_comm (2^u.length) 2]
    omega

theorem leading (w : Word) : number (w++[false])=number w := by
  simp [number_append,number]

def Scan (x y : Row) (w : Word) (m : Mode) :=
  (serial w).Live x y (label m)

variable {x y : Row} {w : Word} {m : Mode} {d : Bool}

theorem Scan.first (h : Scan x y (d::w) m) :
    (gate false d).Live x (Dense.load (serial w).tape y) (label m) :=
  (Device.Live.split (d:=gate false d) (e:=serial w) h).1

theorem Scan.next (h : Scan x y (d::w) m) : Scan (frame x 7) y w (advance d m) := by
  have r := (Device.Live.split (d:=gate false d) (e:=serial w) h).2
  rw [high_step] at r
  exact r

theorem Scan.resume (h : Scan x y w m) :
    Held (frame x (7*w.length)) y (label (last w m)) := by
  rw [←act,←cost]
  exact (serial w).run h

theorem Scan.suffix {u v : Word} (h : Scan x y (u++v) m) :
    Scan (frame x (7*u.length)) y v (last u m) := by
  induction u generalizing x m with
  | nil => rwa [List.length_nil,Nat.mul_zero,frame_zero,last]
  | cons d u ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,frame_add,last]
    exact ih h.next

private theorem local_balance (d : Bool) (m : Mode) :
    (d ^^ active m).toNat+(debt m).toNat+2*(credit (advance d m)).toNat=
      d.toNat+(credit m).toNat+2*(debt (advance d m)).toNat := by
  cases m <;> decide +revert +kernel

theorem Scan.balance (h : Scan x y w m) :
    opened x w.length=number w ∧
    closed x w.length+(debt m).toNat+2^w.length*(credit (last w m)).toNat=
      number w+(credit m).toNat+2^w.length*(debt (last w m)).toNat := by
  induction w generalizing x m with
  | nil => simp [opened,closed,number,last,Nat.add_comm]
  | cons d w ih =>
    obtain ⟨r,t⟩ := ih h.next
    obtain ⟨a,_,b⟩ := higher h.first
    have e := local_balance d m
    rw [List.length_cons,opened,closed,a,b,r,number,last,Nat.pow_succ,
      Nat.mul_right_comm (2^w.length) 2 (credit _).toNat,
      Nat.mul_right_comm (2^w.length) 2 (debt _).toNat]
    exact ⟨rfl,by omega⟩

end Rule30.Two.Renewal.Binary
