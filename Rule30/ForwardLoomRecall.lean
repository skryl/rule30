import Rule30.ForwardLoomProbeStore

/-! Remove the sentinel from Seam. This exposes actual exhaustion
of the cyclic tag tape, as opposed to the distinguished issue 11. -/
namespace Rule30.ForwardLoom.Recall
open Seam

def raw : Word → Word
  | [] => []
  | b::w => b::false::true::false::raw w

def train : Word → Word
  | [] => []
  | b::w => opt b ++ pad ++ train w

def beginAt (u : Word) := CTS.initial program (raw u)
def ready (q : Bool) (v : Word) (n : Nat) := node q (train v ++ pile n)
def entryTime (u : Word) (n : Nat) := 4*u.length+2*(u.length+n)

private theorem group (b : Bool) (w z : Word) :
    after (node false (b::false::true::false::(w++z))) 4=
      node false (w ++ (z++(opt b++pad))) := by
  cases b <;> simp [after,iterateSource,node,phase,CTS.next,program,opt,pair,pad,List.append_assoc] <;> decide

theorem pass (w z : Word) :
    after (node false (raw w++z)) (4*w.length)=node false (z++train w) := by
  induction w generalizing z with
  | nil => simp [raw,train,after,iterateSource]
  | cons b w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,raw,train,←List.append_assoc,combine]
    simp only [List.cons_append]
    rw [group,ih]

theorem firstPass (u : Word) :
    after (beginAt u) (4*u.length)=ready false u 0 := by
  have e := pass u []
  rw [List.append_nil,List.nil_append] at e
  rw [ready,pile,List.append_nil]
  exact e

theorem amount (u : Word) : (raw u).length=4*u.length := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [raw,ih,Nat.mul_succ]

theorem input (u v : Word) (b : Bool) :
    issued (after (beginAt (u++b::v)) (4*u.length))=opt b := by
  suffices h : ∀z,issued (after (node false (raw (u++b::v)++z)) (4*u.length))=opt b by
    have e := h []
    rw [List.append_nil] at e
    exact e
  induction u with
  | nil => intro z; cases b <;> rfl
  | cons c u ih =>
    intro z
    rw [List.cons_append,raw,List.length_cons,Nat.mul_succ,Nat.add_comm,combine]
    simp only [List.cons_append]
    rw [group]
    exact ih _

end Rule30.ForwardLoom.Recall
