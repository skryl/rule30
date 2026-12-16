import Rule30.DoubleTapePentRadixThreeRead

/-! A physical cyclic-tag step with seven editable serial contacts.
The first three inputs are the old queue. The fourth is the live
append enable. The last three inputs are the new queue. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Seven
open Hub (first second third shift)
open Toggle (routeIn)
open Three (output)
open Ivy.Fifo (takeOne Word)

def rotate (i : Value) := shift i (first i)
def enable (v : Word) (i : Value) := first i && !v.isEmpty
def merge (m i : Value) : Value :=
  Queue.input ((Queue.tape (rotate (rotate i))).tail ++
    if third i then Queue.tape m else [])
def result (v : Word) (i : Value) (t : Bool) :=
  Queue.input ((Queue.tape i).tail ++ if t then v else [])
def update (v : Word) (i : Value) := Queue.input (takeOne v (Queue.tape i))

theorem rotated (i : Value) :
    first (rotate i)=second i ∧ first (rotate (rotate i))=third i ∧
    rotate (rotate (rotate i))=i := by decide +revert +kernel

theorem clip (v : Word) :
    Queue.digits (Queue.tape (Queue.input v))=Queue.digits v := by
  rcases v with _|⟨a,_|⟨b,_|⟨c,z⟩⟩⟩
  · rfl
  · cases a <;> rfl
  · cases a <;> cases b <;> rfl
  · cases a <;> cases b <;> cases c <;> rfl

theorem clip_append (u v : Word) :
    Queue.input (u++Queue.tape (Queue.input v))=Queue.input (u++v) := by
  have same : Queue.digits (u++Queue.tape (Queue.input v))=Queue.digits (u++v) := by
    induction u with
    | nil => exact clip v
    | cons a u ih =>
      simp [Queue.digits] at ih ⊢
      exact ⟨ih.1,ih.2.1⟩
  exact congrArg codeValue same

theorem assembled (m : Word) (i : Value) (t : Bool) :
    merge (Queue.input m) (shift i t)=result m i t := by
  have e : (Queue.tape (rotate (rotate (shift i t)))).tail=(Queue.tape i).tail ∧
      third (shift i t)=t := by decide +revert +kernel
  rw [merge,result,e.1,e.2]
  cases t
  · rfl
  · exact clip_append _ _

theorem update_eq (v : Word) (i : Value) : result v i (enable v i)=update v i := by
  have a : first i=(Queue.tape i).head?.getD false := by decide +revert +kernel
  rw [result,enable,update,a]
  cases Queue.tape i with
  | nil => rfl
  | cons b l => cases b <;> cases v <;> simp [takeOne]

def enterCode := decode 84 0xf38208c4fe184b1091b32e4
def carryCode := decode 84 0x981725adda956e1e1883
def clearCode := decode 84 0x1e075f9823f55aca42b
def exitCode := decode 78 0x1e0ae4b91b55e2c3409

def mergeCode (m : Value) := decode 84 [
  0x1b0e72c08e02b9c60c6e9c3,0x4d0c24c65465af60471621e53,
  0x980553f0e77f40dbd165,0x3019af8f393a1653c75c25,
  0x1b0e72c08e032b2b4d0a463,0x4d0c24c65465ae835d0a20846,
  0x4d0c24c65465ae809b507c2f7,0x88f924eeceefd9df3849d9a5][m.val]!
def enableCode (v : Word) := if v.isEmpty then clearCode else carryCode

set_option maxRecDepth 8000
set_option maxHeartbeats 15000000

theorem enter_cost : cost enterCode=84 := by decide +kernel
theorem carry_cost : cost carryCode=84 := by decide +kernel
theorem clear_cost : cost clearCode=84 := by decide +kernel
theorem exit_cost : cost exitCode=78 := by decide +kernel
theorem merge_cost (m : Value) : cost (mergeCode m)=84 := by decide +revert +kernel

theorem enter_act (i : Value) :
    apply enterCode (entering i)=entry (routeIn first i) := by decide +revert +kernel

theorem carry_act (i : Value) :
    apply carryCode (output i)=entry (routeIn first i) := by decide +revert +kernel

theorem clear_act (i : Value) :
    apply clearCode (output i)=entry (routeIn (fun _ => false) i) := by decide +revert +kernel

theorem exit_act (i : Value) :
    apply exitCode (output i)=entry i := by decide +revert +kernel

theorem merge_act (m i : Value) :
    apply (mergeCode m) (output i)=entry (routeIn first (merge m i)) := by
  decide +revert +kernel

theorem enable_cost (v : Word) : cost (enableCode v)=84 := by
  rw [enableCode]
  split
  · exact clear_cost
  exact carry_cost

theorem enable_act (v : Word) (i : Value) :
    apply (enableCode v) (output i)=entry (routeIn (enable v) i) := by
  cases v
  · rw [show enableCode []=clearCode by rfl,clear_act]
    simp [routeIn,enable]
  · rw [enableCode,if_neg (by simp),carry_act]
    simp [routeIn,enable]

end Rule30.HiddenTile.Holly.Home.Radix.Seven
