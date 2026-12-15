import Rule30.TwoFivePairLatch

/-!
One physical bit of subtraction every 52 ticks. The borrow is active
low on packet bit three. At ticks three and four the freshly written
difference is present on two adjacent sites. The other packet label
survives independently of every arithmetic outcome.
-/
namespace Rule30.Two.Feedback.Five.PairLatch
open Recurrent Control Rule30.Packet Routing.Op
open Rule30.Plan.Packed (join)
set_option Elab.async false

def label (q b : Bool) : State := if b then if q then 4 else 3 else if q then 2 else 1
def chain (d b : Bool) := b && !d
def raw (d q b : Bool) := join 1 19 (code d) (packet (label q b))

theorem label_inj (p a q b : Bool) : label p a=label q b ↔ p=q ∧ a=b :=
  by decide +revert +kernel

theorem low (q b : Bool) : (packet (label q b)).testBit 3=(!b) :=
  by decide +revert +kernel

theorem action (d q b : Bool) :
    (gate d).action (label q b)=label q (chain d b) := by decide +revert +kernel

private theorem signed (d q b : Bool) :
    (evolve (raw d q b) 3).testBit 18=(d ^^ b) ∧
    (evolve (raw d q b) 4).testBit 16=(d ^^ b) := by decide +revert +kernel

def serial : List Bool → Device
  | [] => Device.skip
  | d::w => (gate d).seq (serial w)

def terminal : List Bool → Bool → Bool
  | [],b => b
  | d::w,b => terminal w (chain d b)

def value : List Bool → Nat
  | [] => 0
  | d::w => d.toNat+2*value w

def opened (x : Row) : Nat → Nat
  | 0 => 0
  | n+1 => (!x (-1)).toNat+2*opened (frame x 4) n

def closed (x : Row) : Nat → Nat
  | 0 => 0
  | n+1 => (run x 4 1).toNat+2*closed (frame x 4) n

def Active (x y : Row) (w : List Bool) (q b : Bool) :=
  (serial w).Live x y (label q b)

variable {x y : Row} {q b d : Bool} {w : List Bool}

theorem cost (w : List Bool) : (serial w).cost=4*w.length := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [serial,Device.cost_seq,ih,show (gate d).cost=4 by rfl,List.length_cons]
    omega

theorem serial_action (w : List Bool) (q b : Bool) :
    (serial w).action (label q b)=label q (terminal w b) := by
  induction w generalizing b with
  | nil => rfl
  | cons d w ih => rw [serial,Device.apply_seq,action,ih,terminal]

theorem exact_borrow (w : List Bool) (b : Bool) :
    terminal w b=(b && decide (value w=0)) := by
  induction w generalizing b with
  | nil => simp [value,terminal]
  | cons d w ih =>
    rw [terminal,ih,chain,value,Bool.eq_iff_iff]
    cases b <;> cases d <;> simp <;> omega

theorem bound (w : List Bool) : value w<2^w.length := by
  induction w with
  | nil => decide
  | cons d w ih =>
    rw [value,List.length_cons,Nat.pow_succ]
    cases d <;> simp <;> omega

theorem Active.first (h : Active x y (d::w) q b) :
    (gate d).Live x (Dense.load (serial w).tape y) (label q b) :=
  (Device.Live.split (d:=gate d) (e:=serial w) h).1

theorem Active.next (h : Active x y (d::w) q b) :
    Active (frame x 4) y w q (chain d b) := by
  have e := (Device.Live.split (d:=gate d) (e:=serial w) h).2
  rw [action] at e
  exact e

theorem Active.start (h : Active x y w q b) : x 3=(!b) :=
  (h.data 3 (by decide)).symm.trans (low q b)

theorem Active.register (h : Active x y w q b) :
    Held (frame x (4*w.length)) y (label q (terminal w b)) := by
  have e := (serial w).run h
  rw [serial_action] at e
  rw [←cost]
  exact e

theorem Active.flag (h : Active x y w q b) :
    frame x (4*w.length) 3=(!(b && decide (value w=0))) := by
  rw [←exact_borrow]
  exact (h.register.data 3 (by decide)).symm.trans (low _ _)

theorem Active.word (h : Active x y (d::w) q b) : Has x (-19) 27 (raw d q b) := by
  have a := h.first.base
  have safe' := safe d
  rw [codes,List.all_cons,Bool.and_eq_true] at safe'
  have l : Has x (-19) 19 (code d) :=
    (Routing.Op.readied (Dense.shielded safe'.1)
      (y:=Dense.load [140453,140453,140453] (Dense.load (serial w).tape y)) a).1
  exact l.append h.data

theorem Active.digit (h : Active x y (d::w) q b) :
    x (-1)=(!d) ∧ run x 3 2=(d ^^ b) ∧ run x 4 1=(d ^^ b) ∧
    frame x 4 3=(!(chain d b)) := by
  have r := h.word
  exact ⟨(r 18 (by decide)).symm.trans (by cases d <;> cases q <;> cases b <;> decide),
    (r.after (m:=19) 3 (by decide) 18 (by decide)).symm.trans (signed d q b).1,
    (r.after (m:=17) 4 (by decide) 16 (by decide)).symm.trans (signed d q b).2,h.next.start⟩

theorem Active.edit (h : Active x y (d::w) q b) :
    Active (toggle x (-1)) y ((!d)::w) q b := by
  refine ⟨?_,?_⟩
  · rw [serial,Device.seq,Device.tape_append]
    exact (wire (b:=d) h.first.base).2
  intro i hi
  rw [toggle,if_neg (by omega)]
  exact h.data i hi

theorem Active.balance (h : Active x y w q b) :
    opened x w.length=value w ∧
    closed x w.length+b.toNat=value w+2^w.length*(terminal w b).toNat := by
  induction w generalizing x b with
  | nil => simp [value,opened,closed,terminal]
  | cons d w ih =>
    obtain ⟨a,u⟩ := ih h.next
    obtain ⟨e,_,f,_⟩ := h.digit
    rw [List.length_cons,opened,closed,e,Bool.not_not,f,a,value,terminal,Nat.pow_succ,
      Nat.mul_right_comm (2^w.length) 2 (terminal w (chain d b)).toNat]
    have v : (d ^^ b).toNat+b.toNat=d.toNat+2*(chain d b).toNat := by
      cases d <;> cases b <;> decide
    exact ⟨rfl,by omega⟩

end Rule30.Two.Feedback.Five.PairLatch
