import Rule30.TwoFiveAdd

/-!
An arbitrary number of full adders with no routing maps between
columns. A register has two independent operand bits per column,
least significant first. A single command literal occurs for each
of them, and all samples use one actual Rule 30 evolution.
-/
namespace Rule30.Two.Feedback.Five.Add.Word
open Recurrent Control
open Write (label)
open PairLatch (value bound)
set_option Elab.async false

def device : List Column → Device
  | [] => Device.skip
  | u::w => u.device.seq (device w)

def carry : List Column → Bool → Bool
  | [],b => b
  | u::w,b => carry w (u.carry b)

def sum : List Column → Bool → List Bool
  | [],_ => []
  | u::w,b => u.total b::sum w (u.carry b)

def xBits (w : List Column) := w.map Column.x
def yBits (w : List Column) := w.map Column.y
def X (w : List Column) := value (xBits w)
def Y (w : List Column) := value (yBits w)
def total (w : List Column) (b : Bool) := X w+Y w+b.toNat

def samples (x : Row) (f : Row → Bool) : Nat → List Bool
  | 0 => []
  | n+1 => f x::samples (frame x 10) f n

def launch (w : List Column) (x : Row) := frame x (10*w.length)
def Active (w : List Column) (x y : Row) (b : Bool) := (device w).Live x y (label b)
def propagates (w : List Column) := ∀ u∈w, u.x≠u.y

variable {x y : Row} {u : Column} {w v : List Column} {b : Bool}

theorem length (w : List Column) (b : Bool) : (sum w b).length=w.length := by
  induction w generalizing b with
  | nil => rfl
  | cons u w ih => rw [sum,List.length_cons,List.length_cons,ih]

theorem balance (w : List Column) (b : Bool) :
    value (sum w b)+2^w.length*(carry w b).toNat=total w b := by
  induction w generalizing b with
  | nil => simp [sum,total,X,Y,xBits,yBits,value,carry]
  | cons u w ih =>
    have a := u.balance b
    have e := ih (u.carry b)
    unfold total X Y xBits yBits at e ⊢
    rw [sum,carry,List.map_cons,List.map_cons,value,value,value,List.length_cons,
      Nat.pow_succ,Nat.mul_right_comm (2^w.length) 2 (carry w (u.carry b)).toNat]
    omega

theorem overflow (w : List Column) (b : Bool) :
    carry w b=true ↔ 2^w.length≤total w b := by
  have a := balance w b
  have e := bound (sum w b)
  rw [length] at e
  cases h : carry w b <;> simp [h] at a ⊢ <;> omega

theorem low (w : List Column) (b : Bool) : value (sum w b)=total w b%2^w.length := by
  have a := bound (sum w b)
  rw [length] at a
  rw [←balance,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a]

theorem cost (w : List Column) : (device w).cost=10*w.length := by
  induction w with
  | nil => rfl
  | cons u w ih =>
    rw [device,Device.cost_seq,Column.cost,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem action (w : List Column) (b : Bool) :
    (device w).action (label b)=label (carry w b) := by
  induction w generalizing b with
  | nil => rfl
  | cons u w ih => rw [device,Device.apply_seq,Column.action,ih,carry]

theorem Active.head (h : Active (u::w) x y b) :
    u.device.Live x (Dense.load (device w).tape y) (label b) :=
  (Device.Live.split (d:=u.device) (e:=device w) h).1

theorem Active.next (h : Active (u::w) x y b) : Active w (frame x 10) y (u.carry b) := by
  have a := (Device.Live.split (d:=u.device) (e:=device w) h).2
  rw [Column.action] at a
  exact a

theorem Active.changed (h : Active (u::w) x y b) (e : Bool) :
    Active w (finish (swap x e)) y (u.carry b ^^ e) := Column.changed h.head e

theorem Active.wires (h : Active w x y b) :
    samples x left w.length=xBits w ∧ samples x right w.length=yBits w ∧
      samples x result w.length=sum w b := by
  induction w generalizing x b with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons u w ih =>
    obtain ⟨a,_,c,_⟩ := Column.digits h.head
    obtain ⟨p,q,g⟩ := ih h.next
    rw [List.length_cons,samples,samples,samples,a,c,Column.answer h.head,p,q,g]
    exact ⟨rfl,rfl,rfl⟩

theorem Active.equation (h : Active w x y b) :
    value (samples x result w.length)+2^w.length*(carry w b).toNat=
      value (samples x left w.length)+value (samples x right w.length)+b.toNat := by
  obtain ⟨a,c,d⟩ := h.wires
  rw [a,c,d]
  exact balance _ _

theorem Active.done (h : Active w x y b) :
    Held (launch w x) y (label (carry w b)) := by
  have a := (device w).run h
  rw [action] at a
  rw [launch,←cost]
  exact a

theorem Active.rails (h : Active w x y b) :
    x 3=b ∧ x 5=(!b) := by
  have a : (packet (label b)).testBit 3=b ∧ (packet (label b)).testBit 5=(!b) := by
    cases b <;> decide
  have p : Held x (Dense.load (device w).tape y) (label b) := h
  exact ⟨(p.data 3 (by decide)).symm.trans a.1,(p.data 5 (by decide)).symm.trans a.2⟩

theorem Active.pass (h : Active (u::w) x y b) (ne : u.x≠u.y) (e : Bool) :
    run (swap x e) 48 (-55)=swap x e (-33) := by
  have a : Active w (finish (swap x e)) y (!(swap x e (-33))) := Column.propagates h.head e ne
  exact a.rails.2.trans (Bool.not_not _)

theorem Active.advance (h : Active (w++v) x y b) :
    Active v (launch w x) y (carry w b) := by
  induction w generalizing x b with
  | nil => rw [launch,List.length_nil,Nat.mul_zero,frame_zero];exact h
  | cons u w ih =>
    rw [launch,List.length_cons,Nat.mul_succ,Nat.add_comm,frame_add,carry]
    exact ih h.next

theorem through (w : List Column) (h : propagates w) (b : Bool) : carry w b=b := by
  induction w generalizing b with
  | nil => rfl
  | cons u w ih =>
    have ne := h _ List.mem_cons_self
    rw [carry,ih (fun _ e => h _ (List.mem_cons_of_mem _ e)),Column.carry]
    revert ne
    cases u.x <;> cases u.y <;> cases b <;> decide

theorem carry_append (w v : List Column) (b : Bool) : carry (w++v) b=carry v (carry w b) := by
  induction w generalizing b with
  | nil => rfl
  | cons u w ih => rw [List.cons_append,carry,ih,carry]

theorem sum_append (w v : List Column) (b : Bool) :
    sum (w++v) b=sum w b++sum v (carry w b) := by
  induction w generalizing b with
  | nil => rfl
  | cons u w ih => rw [List.cons_append,sum,sum,carry,List.cons_append,ih]

end Rule30.Two.Feedback.Five.Add.Word
