import Rule30.TwoFivePick

/-!
A single scan of interleaved X and Y words. The input PC selects X
when true and Y when false. Every pair returns to the same PC, and
each bank has its own literal reads and difference sites.
-/
namespace Rule30.Two.Feedback.Five.Pick
open Recurrent Control Rule30.Packet Routing.Op
set_option Elab.async false

abbrev Digit := Bool × Bool
abbrev Word := List Digit

def bit (d : Digit) (r : Bool) := if r then d.1 else d.2
def spend (r q b : Bool) := decide (r=q) && b
def advance (d : Digit) (q b : Bool) := b && !(bit d q)
def pair (d : Digit) := (gate d.1).seq (gate d.2)

def serial : Word → Device
  | [] => Device.skip
  | d::w => (pair d).seq (serial w)

def terminal : Word → Bool → Bool → Bool
  | [],_,b => b
  | d::w,q,b => terminal w q (advance d q b)

def value : Word → Bool → Nat
  | [],_ => 0
  | d::w,r => (bit d r).toNat+2*value w r

def bank (x : Row) (r : Bool) := if r then x else frame x 4

def opened (x : Row) : Nat → Bool → Nat
  | 0,_ => 0
  | n+1,r => (!bank x r (-1)).toNat+2*opened (frame x 8) n r

def closed (x : Row) : Nat → Bool → Nat
  | 0,_ => 0
  | n+1,r => (run (bank x r) 4 1).toNat+2*closed (frame x 8) n r

def Active (x y : Row) (w : Word) (q b : Bool) :=
  (serial w).Live x y (label q b)

variable {x y : Row} {q b : Bool} {d : Digit} {w : Word}

private theorem together (d : Digit) (q b : Bool) :
    chain d.2 (!q) (chain d.1 q b)=advance d q b := by
  obtain ⟨a,c⟩ := d
  cases a <;> cases c <;> cases q <;> cases b <;> decide

theorem pair_action (d : Digit) (q b : Bool) :
    (pair d).action (label q b)=label q (advance d q b) := by
  rw [pair,Device.apply_seq,action,action,Bool.not_not,together]

theorem cost (w : Word) : (serial w).cost=8*w.length := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [serial,Device.cost_seq,ih,show (pair d).cost=8 by rfl,List.length_cons]
    omega

theorem serial_action (w : Word) (q b : Bool) :
    (serial w).action (label q b)=label q (terminal w q b) := by
  induction w generalizing b with
  | nil => rfl
  | cons d w ih => rw [serial,Device.apply_seq,pair_action,ih,terminal]

theorem exact_borrow (w : Word) (q b : Bool) :
    terminal w q b=(b && decide (value w q=0)) := by
  induction w generalizing b with
  | nil => simp [value,terminal]
  | cons d w ih =>
    rw [terminal,ih,advance,value,Bool.eq_iff_iff]
    cases b <;> cases bit d q <;> simp <;> omega

theorem bound (w : Word) (r : Bool) : value w r<2^w.length := by
  induction w with
  | nil => simp [value]
  | cons d w ih =>
    rw [value,List.length_cons,Nat.pow_succ]
    cases bit d r <;> simp <;> omega

theorem Active.first (h : Active x y (d::w) q b) :
    (pair d).Live x (Dense.load (serial w).tape y) (label q b) :=
  (Device.Live.split (d:=pair d) (e:=serial w) h).1

theorem Active.next (h : Active x y (d::w) q b) :
    Active (frame x 8) y w q (advance d q b) := by
  have e := (Device.Live.split (d:=pair d) (e:=serial w) h).2
  rw [pair_action] at e
  exact e

theorem Active.start (h : Active x y w q b) : x 4=q ∧ x 7=b := registers h

theorem Active.register (h : Active x y w q b) :
    Held (frame x (8*w.length)) y (label q (terminal w q b)) := by
  have e := (serial w).run h
  rw [serial_action] at e
  rw [←cost]
  exact e

theorem Active.flag (h : Active x y w q b) :
    frame x (8*w.length) 4=q ∧ frame x (8*w.length) 7=(b && decide (value w q=0)) := by
  rw [←exact_borrow]
  exact registers h.register

theorem Active.digit (h : Active x y (d::w) q b) (r : Bool) :
    let a := bank x r
    a 4=decide (r=q) ∧ (a 4 && a 7)=spend r q b ∧ a (-1)=(!(bit d r)) ∧
    run a 3 2=(bit d r ^^ spend r q b) ∧ run a 4 1=(bit d r ^^ spend r q b) := by
  obtain ⟨l,j⟩ := Device.Live.split (d:=gate d.1) (e:=gate d.2) h.first
  rw [action] at j
  dsimp only
  cases r
  · have e : decide (false=q)=(!q) := by cases q <;> decide
    have f : spend false q b=((!q) && chain d.1 q b) := by
      cases q <;> cases b <;> simp [spend,chain]
    rw [e,f,show bank x false=frame x (gate d.1).cost by rfl,
      (registers j).1,(registers j).2]
    exact ⟨rfl,rfl,Pick.digit j⟩
  have e : decide (true=q)=q := by cases q <;> decide
  rw [spend,e,show bank x true=x by rfl,h.start.1,h.start.2]
  exact ⟨rfl,rfl,Pick.digit l⟩

theorem Active.balance (h : Active x y w q b) (r : Bool) :
    opened x w.length r=value w r ∧
    closed x w.length r+(spend r q b).toNat=
      value w r+2^w.length*(spend r q (terminal w q b)).toNat := by
  induction w generalizing x b with
  | nil => simp [value,opened,closed,terminal]
  | cons d w ih =>
    obtain ⟨a,u⟩ := ih h.next
    obtain ⟨_,_,e,_,f⟩ := h.digit r
    rw [List.length_cons,opened,closed,e,Bool.not_not,f,a,value,terminal,Nat.pow_succ,
      Nat.mul_right_comm (2^w.length) 2 (spend r q (terminal w q (advance d q b))).toNat]
    have v : (bit d r ^^ spend r q b).toNat+(spend r q b).toNat=
        (bit d r).toNat+2*(spend r q (advance d q b)).toNat := by
      by_cases hr : r=q
      · subst r
        simp only [spend,advance,decide_true,Bool.true_and]
        cases b <;> cases bit d q <;> decide
      simp [spend,hr]
    exact ⟨rfl,by omega⟩

theorem Active.suffix {u v : Word} (h : Active x y (u++v) q b) :
    Active (frame x (8*u.length)) y v q (terminal u q b) := by
  induction u generalizing x b with
  | nil => rwa [List.length_nil,Nat.mul_zero,frame_zero,terminal]
  | cons d u ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,frame_add,terminal]
    exact ih h.next

end Rule30.Two.Feedback.Five.Pick
