import Rule30.TwoFiveTandem
import Rule30.TwoFivePairBorrow

/-!
A pipelined pair of full-width debits. The observable output of
the first is the input of the second, including at underflow.
-/
namespace Rule30.Two.Feedback.Five.Tandem
open Recurrent Control Rule30.Packet Routing.Op
open PairLatch (value terminal exact_borrow)
set_option Elab.async false

def serial : List Bool → Device
  | [] => Device.skip
  | d::w => (gate d).seq (serial w)

def subtract : List Bool → Bool → List Bool
  | [],_ => []
  | d::w,b => (d ^^ b)::subtract w (take d b)

def opened (x : Row) : Nat → List Bool
  | 0 => []
  | n+1 => x (-1)::opened (frame x 5) n

def firstWord (x : Row) : Nat → List Bool
  | 0 => []
  | n+1 => run x 3 2::firstWord (frame x 5) n

def secondWord (x : Row) : Nat → List Bool
  | 0 => []
  | n+1 => run x 4 3::secondWord (frame x 5) n

def Active (x y : Row) (w : List Bool) (b c : Bool) :=
  (serial w).Live x y (label b c)

variable {x y : Row} {d b c : Bool} {w : List Bool}

theorem length (w : List Bool) (b : Bool) : (subtract w b).length=w.length := by
  induction w generalizing b with
  | nil => rfl
  | cons d w ih => rw [subtract,List.length_cons,List.length_cons,ih]

theorem balance (w : List Bool) (b : Bool) :
    value (subtract w b)+b.toNat=value w+2^w.length*(terminal w b).toNat := by
  induction w generalizing b with
  | nil => simp [subtract,value,terminal]
  | cons d w ih =>
    have z := ih (take d b)
    have e : (d ^^ b).toNat+b.toNat=d.toNat+2*(take d b).toNat := by
      cases d <;> cases b <;> decide
    rw [subtract,value,value,terminal,List.length_cons,Nat.pow_succ,
      show PairLatch.chain d b=take d b by rfl,
      Nat.mul_right_comm (2^w.length) 2 (terminal w (take d b)).toNat]
    omega

theorem zero_first (w : List Bool) (b : Bool) (n : 0<w.length) :
    value (subtract w b)=0 ↔ value w=b.toNat := by
  have z := balance w b
  rw [exact_borrow] at z
  cases b
  · simp at z
    simp [z]
  have k : 1<2^w.length := Nat.one_lt_two_pow (by omega)
  by_cases e : value w=0
  · simp [e] at z ⊢
    omega
  simp [e] at z ⊢
  omega

theorem cost (w : List Bool) : (serial w).cost=5*w.length := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    rw [serial,Device.cost_seq,ih,show (gate d).cost=5 by rfl,List.length_cons]
    omega

theorem serial_action (w : List Bool) (b c : Bool) :
    (serial w).action (label b c)=label (terminal w b) (terminal (subtract w b) c) := by
  induction w generalizing b c with
  | nil => rfl
  | cons d w ih => rw [serial,Device.apply_seq,action,ih,subtract,terminal,terminal];rfl

theorem Active.first (h : Active x y (d::w) b c) :
    (gate d).Live x (Dense.load (serial w).tape y) (label b c) :=
  (Device.Live.split (d:=gate d) (e:=serial w) h).1

theorem Active.next (h : Active x y (d::w) b c) :
    Active (frame x 5) y w (take d b) (take (d ^^ b) c) := by
  have e := (Device.Live.split (d:=gate d) (e:=serial w) h).2
  rw [action] at e
  exact e

theorem Active.start (h : Active x y w b c) : x 3=b ∧ x 7=c := registers h

theorem Active.register (h : Active x y w b c) :
    Held (frame x (5*w.length)) y (label (terminal w b) (terminal (subtract w b) c)) := by
  have e := (serial w).run h
  rw [serial_action] at e
  rw [←cost]
  exact e

theorem Active.words (h : Active x y w b c) :
    opened x w.length=w ∧ firstWord x w.length=subtract w b ∧
    secondWord x w.length=subtract (firstWord x w.length) c := by
  induction w generalizing x b c with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons d w ih =>
    obtain ⟨a,f,g⟩ := ih h.next
    obtain ⟨j,e,_,_,v⟩ := digit h.first
    rw [List.length_cons,opened,firstWord,secondWord,j,v,e,a,g,f,subtract,subtract]
    exact ⟨rfl,rfl,rfl⟩

theorem Active.equations (h : Active x y w b c) :
    let a := firstWord x w.length
    let e := secondWord x w.length
    let z := frame x (5*w.length)
    value a+b.toNat=value w+2^w.length*(z 3).toNat ∧
    value e+c.toNat=value a+2^w.length*(z 7).toNat ∧
    z 3=(b && decide (value w=0)) ∧ z 7=(c && decide (value a=0)) := by
  obtain ⟨_,f,g⟩ := h.words
  obtain ⟨a,t⟩ := registers h.register
  dsimp only
  rw [g,f,a,t]
  have k := balance (subtract w b) c
  rw [length] at k
  exact ⟨balance w b,k,exact_borrow _ _,exact_borrow _ _⟩

theorem Active.edit (h : Active x y (d::w) b c) :
    Active (toggle x (-1)) y ((!d)::w) b c := by
  refine ⟨?_,?_⟩
  · rw [serial,Device.seq,Device.tape_append]
    exact (wire (b:=d) h.first.base).2
  intro i hi
  rw [toggle,if_neg (by omega)]
  exact h.data i hi

theorem Active.suffix {u v : List Bool} (h : Active x y (u++v) b c) :
    Active (frame x (5*u.length)) y v (terminal u b) (terminal (subtract u b) c) := by
  induction u generalizing x b c with
  | nil => rw [List.length_nil,Nat.mul_zero,frame_zero];exact h
  | cons d u ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,frame_add,subtract,terminal,terminal]
    exact ih h.next

theorem terminal_append (u v : List Bool) (b : Bool) :
    terminal (u++v) b=terminal v (terminal u b) := by
  induction u generalizing b with
  | nil => rfl
  | cons d u ih => rw [List.cons_append,terminal,ih];rfl

theorem subtract_append (u v : List Bool) (b : Bool) :
    subtract (u++v) b=subtract u b++subtract v (terminal u b) := by
  induction u generalizing b with
  | nil => rfl
  | cons d u ih =>
    rw [List.cons_append,subtract,subtract,terminal,List.cons_append,ih]
    rfl

theorem zero_append (u v : List Bool) :
    value (u++v)=0 ↔ value u=0 ∧ value v=0 := by
  induction u with
  | nil => simp [value]
  | cons d u ih =>
    rw [List.cons_append,value,value]
    omega

end Rule30.Two.Feedback.Five.Tandem
