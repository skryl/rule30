import Rule30.LampStopCarrier29Header

/-! The single raw control and a finite stack of independent input slots. -/
namespace Rule30.LampStop.Carrier29
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

def cells : List Bool → Nat → Nat → Bool
  | [],_,_ => false
  | b::v,p,i => if i<715 then (word b p).testBit i else cells v (p+5) (i-715)

def board (fire : Bool) (v : List Bool) : Row := fun i =>
  if -1≤i then tip fire (i+1).toNat else cells v 23 (-2-i).toNat

variable {x : Row} {n p t : Nat} {b : Bool} {u v w : List Bool}

theorem ready (fire : Bool) (v : List Bool) : Ready (board fire v) fire := by
  intro i
  rw [board,if_pos (by omega),show (-1+(i:Int)+1).toNat=i by omega]

theorem control (v : List Bool) (j : Int) :
    board true v j=(if j=8 then false else board false v j) ∧ board false v 8=true := by
  have a := ready false v 9
  rw [show -1+↑(9:Nat)=(8:Int) by decide,(selector 9).2] at a
  refine ⟨?_,a⟩
  by_cases l : -1≤j
  · rw [board,board,if_pos l,if_pos l,(selector _).1]
    by_cases q : j=8
    · rw [if_pos q,if_pos (by omega)]
    rw [if_neg q,if_neg (by omega)]
  rw [board,board,if_neg l,if_neg l,if_neg (by omega : j≠8)]

theorem packed_of_cells (h : ∀i : Nat,x (-↑(n+i:Nat))=cells v p i) :
    Packed x n p v := by
  induction v generalizing n p with
  | nil => trivial
  | cons b v ih =>
    refine ⟨?_,ih (n:=n+715) (p:=p+5) ?_⟩
    · intro i l
      rw [h,cells,if_pos l]
    · intro i
      rw [Nat.add_assoc,h,cells,if_neg (by omega),
        show 715+i-715=i by omega]

theorem placed (fire : Bool) (v : List Bool) : Packed (board fire v) 2 23 v := by
  apply packed_of_cells
  intro i
  rw [board,if_neg (by omega),show ((-2:Int)- -↑(2+i:Nat)).toNat=i by omega]

theorem index (fire : Bool) (u v : List Bool) (b : Bool) (i : Nat) (l : i<715) :
    board fire (u++b::v) (-↑(2+715*u.length+i:Nat))=(word b (23+5*u.length)).testBit i := by
  have f (u : List Bool) (p : Nat) :
      cells (u++b::v) p (715*u.length+i)=(word b (p+5*u.length)).testBit i := by
    induction u generalizing p with
    | nil => simp [cells,l]
    | cons a u ih =>
      rw [List.cons_append,List.length_cons,cells,if_neg (by omega),
        show 715*(u.length+1)+i-715=715*u.length+i by omega,ih]
      rw [show p+5+5*u.length=p+5*(u.length+1) by omega]
  rw [board,if_neg (by omega),
    show ((-2:Int)- -↑(2+715*u.length+i:Nat)).toNat=715*u.length+i by omega,f]

theorem independent (fire : Bool) (u v : List Bool) (i : Nat) (l : i<715) :
    ∃a d : Bool,∀ b : Bool, board fire (u++b::v) (-↑(2+715*u.length+i:Nat))=
      (if b then a else d) := by
  exact ⟨(word true (23+5*u.length)).testBit i,(word false (23+5*u.length)).testBit i,
    fun b => by rw [index _ _ _ _ _ l];cases b <;> rfl⟩

theorem complement (p : Nat) :
    (word true p).testBit 59=(!(word false p).testBit 59) := by
  have a : ∀i : Fin 29, (phase true i.val).testBit 59=(!(phase false i.val).testBit 59) := by
    decide +kernel
  exact a ⟨p%29,by omega⟩

theorem west (fire : Bool) (v : List Bool) (i : Int) (l : i < -↑(1+715*v.length:Nat)) :
    board fire v i=false := by
  have f (v : List Bool) (p j : Nat) (q : 715*v.length≤j) : cells v p j=false := by
    induction v generalizing p j with
    | nil => rfl
    | cons b v ih =>
      rw [List.length_cons] at q
      rw [cells,if_neg (by omega),ih _ _ (by omega)]
  rw [board,if_neg (by omega),f _ _ _ (by omega)]

theorem east_period (fire : Bool) (v : List Bool) (i : Int) (l : 19≤i) :
    board fire v (i+35)=board fire v i := by
  rw [board,board,if_pos (by omega),if_pos (by omega),
    tip,tip,if_neg (by omega),if_neg (by omega),east,east]
  rw [show (i+35+1).toNat%35=(i+1).toNat%35 by omega]

end Rule30.LampStop.Carrier29
