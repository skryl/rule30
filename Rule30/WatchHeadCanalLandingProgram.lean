import Rule30.WatchHeadCanalLandingPort

/-! The eight raw cyclic appendants. Keeping P arbitrary includes
the instance 1011. No universality assumption is used. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
namespace Eight
open Compass.Pulse (Word)
open Pattern (zeros)

def X (b : Bool) : Word := [!b,b,false,false,false,false,false,false]
def Y (b : Bool) : Word := [false,false,!b,b,false,false,false,false]
def Z := zeros 4
def input (w : Word) := w.flatMap X
def production (P : Word) := P.flatMap Y
def table (P : Word) : List Word :=
  [Y false++Z,Y true++Z,X false,X true,Y false++Z,production P++Z,[],[]]

def program (P : Word) : CTS.Program := ⟨8,by decide,fun j => (table P)[j.val]!⟩
def tape (P w : Word) (k : Nat) := Unison.tapeAt (program P) (input w) k
def P0 : Word := [true,false,true,true]

theorem source (P : Word) : List.ofFn (program P).rules=table P := by
  repeat rw [List.ofFn_succ]
  rfl

theorem inputWidth (w : Word) : (input w).length=8*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    unfold input at *
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    rfl

theorem outputWidth (P : Word) : (production P).length=8*P.length := by
  induction P with
  | nil => rfl
  | cons b P ih =>
    unfold production at *
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    rfl

theorem shape (P : Word) :
    Fast.shape (program P)=[12,12,8,8,12,8*P.length+4,0,0] := by
  rw [Fast.shape,source,table]
  simp only [List.map_cons,List.length_append,outputWidth]
  rfl

theorem width (P : Word) : (Fast.raw (program P)).length=56+8*P.length := by
  rw [Fast.raw,←Fast.size,show List.map List.length _=Fast.shape (program P) from rfl,shape]
  simp only [List.sum_cons,List.sum_nil]
  omega

theorem period (P : Word) : (base (program P)).P=2^(56+8*P.length) := by
  rw [base,Flare.Focus.power,Flare.Focus.orderOf,width]
  congr 1
  omega

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem residual :
    tape P0 [false] 30=true::zeros 9 ∧
    tape P0 [false] 31=zeros 9 ∧ tape P0 [false] 32=zeros 8 ∧
    tape P0 [false] 39=[false] ∧ tape P0 [false] 40=[] := by decide +kernel

end Eight
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Landing
