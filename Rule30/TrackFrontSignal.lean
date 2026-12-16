import Rule30.CouplerWicketListen

namespace Rule30.TrackFront.Signal
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
open Coupler.Wicket (Ready Low FirstLow before hold mask)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 700000

/-! A six-tick recognition word on the same site as the Wicket
input. Each sample uses the ordinary Rule 30 orbit. -/

def pin (x : Row) (a : Int) (t : Nat) := run x t (a+3)

def code (x : Row) (a : Int) (t : Nat) :=
  pin x a t=true ∧ pin x a (t+1)=false ∧ pin x a (t+2)=true ∧
  pin x a (t+3)=false ∧ pin x a (t+4)=false ∧ pin x a (t+5)=true

def shortCode (x : Row) (a : Int) (t : Nat) :=
  pin x a t=true ∧ pin x a (t+1)=false ∧ pin x a (t+2)=false ∧
  pin x a (t+3)=true ∧ pin x a (t+4)=false

def edge (v : Nat) : Nat → Nat
  | 0 => v
  | j+1 => Center.driven (edge v j) (bit (1+39*↑(6+j:Nat))) % 2^(8-j)

def tailBit (v : Nat) (j : Nat) := (edge v j).testBit 3

def End (f : Nat → Bool) :=
  f 1=false ∧
  ((f 5=false → f 0=true ∧ f 2=false ∧ f 3=true ∧ f 4=false) ∧
   (f 5=true → f 2=f 3 ∧ (f 3=true → f 4=true)))

instance instEnd (f : Nat → Bool) : Decidable (End f) := by
  unfold End;infer_instance

theorem endTable : ∀v : Fin 512,(mask 6).testBit (v.val%256)=true →
    End (tailBit v.val) := by decide +kernel

variable {x : Row} {a : Int} {k t : Nat}

theorem extend (h : Ready x a) (b : pin x a 0=true) (j : Nat) (l : j≤5) :
    edge (word (run x 6) a 9) j=word (run x (6+j)) a (9-j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have f := hold h.1 (fun d=>Bool.false_ne_true ((h.2.1.mp d).symm.trans b))
      (t:=6+j) (by omega)
    have e := f.1 (a-1) (by omega)
    rw [show 2+39*↑(6+j:Nat)+(a-1-a)=1+39*↑(6+j:Nat) by omega] at e
    have w := Center.Masks.word_next (run x (6+j)) (a-1) (8-j)
    rw [Int.sub_add_cancel,e,show 8-j+1=9-j by omega] at w
    rw [edge,ih (by omega),show 9-(j+1)=8-j by omega]
    exact w.symm

end Rule30.TrackFront.Signal
