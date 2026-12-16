import Rule30.TrackCableResult

namespace Rule30.TrackSeed
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)

def pad (u : Word) := u.length+2

def input (u : Word) : Row := fun i =>
  if i= -(pad u:Int) ∨ i=pad u then true
  else if -(u.length:Int)<i ∧ i≤0 then u[(-i).toNat]?.getD false else false

theorem data (u : Word) (i : Nat) (l : i<u.length) : input u (-↑i)=u[i] := by
  rw [input,if_neg (by unfold pad;omega),if_pos (by omega),Int.neg_neg,
    show (i:Int).toNat=i by omega,List.getElem?_eq_getElem l];rfl

theorem blank (u : Word) (i : Int) (l : i< -(pad u:Int) ∨ pad u<i) :
    input u i=false := by
  rw [input,if_neg (by omega),if_neg (by unfold pad at l;omega)]

theorem bound (u : Word) :
    input u (-(pad u:Int))=true ∧ input u (-(pad u:Int)+1)=false ∧ input u (pad u)=true := by
  refine ⟨if_pos (.inl rfl),?_,if_pos (.inr rfl)⟩
  rw [input,if_neg (by unfold pad;omega),if_neg (by unfold pad;omega)]

theorem left (u : Word) (t : Nat) :
    run (input u) t (-(pad u:Int)-↑t)=true ∧
    ∀i,i< -(pad u:Int)-↑t → run (input u) t i=false := by
  induction t with
  | zero =>
    simp only [run,Int.natCast_zero,Int.sub_zero]
    exact ⟨(bound u).1,fun i l => blank u _ (.inl l)⟩
  | succ t ih =>
    rw [run]
    constructor
    · rw [step,ih.2 _ (by omega),ih.2 _ (by omega),
        show -(pad u:Int)-↑(t+1:Nat)+1= -(pad u:Int)-↑t by omega,ih.1];rfl
    intro i h
    rw [step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)];rfl

theorem right (u : Word) (t : Nat) :
    run (input u) t ((pad u:Int)+↑t)=true ∧
    ∀i,(pad u:Int)+↑t<i → run (input u) t i=false := by
  induction t with
  | zero =>
    simp only [run,Int.natCast_zero,Int.add_zero]
    exact ⟨(bound u).2.2,fun i l => blank u _ (.inr l)⟩
  | succ t ih =>
    rw [run]
    constructor
    · rw [step,ih.2 ((pad u:Int)+↑(t+1:Nat)) (by omega),ih.2 ((pad u:Int)+↑(t+1:Nat)+1) (by omega),
        show (pad u:Int)+↑(t+1:Nat)-1=(pad u:Int)+↑t by omega,ih.1];rfl
    intro i h
    rw [step,ih.2 _ (by omega),ih.2 _ (by omega),ih.2 _ (by omega)];rfl

end Rule30.TrackSeed
