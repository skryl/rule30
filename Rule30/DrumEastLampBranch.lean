import Rule30.DrumEastLampExtraCheck

/-! The common 660-command slot interface for ordinary gates,
conditional front XOR, conditional restriction and four additional
conditional families. The original five-bit opcodes are unchanged. -/
namespace Rule30.DrumEast.Lamp.Branch
open Recurrent (frame)
open DrumMirror.Rail (Held)
open Stream (left)
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

abbrev Pair := Bool × Bool
def gate (k : Nat) : Gate.Op := ⟨k%16,by omega⟩
def negative (k : Nat) := k%2==1

def extra (k : Nat) : Extra.Kind := ⟨k/2%4,by omega⟩

def write (k : Nat) (d a b : Bool) : Bool :=
  if k<16 then Gate.result (gate k) a b
  else if k<18 then xor a (b && xor d (negative k))
  else if k<32 then restrict a b (xor d (negative k))
  else Extra.output a b (xor d (negative k)) (extra k)

def step (k : Nat) (d : Bool) (q : Pair) := (q.2,write k d q.1 q.2)

def suffix (k : Nat) (f : Bool) :=
  if k<18 then Stream.after .front (xor f (negative k))
  else if k<32 then after (xor f (negative k))
  else Extra.after (extra k) (xor f (negative k))

def script (k : Nat) (d f : Bool) :=
  if k<16 then Gate.script (gate k)
  else left (xor d f)++suffix k f

theorem count (k : Nat) (d f : Bool) : (script k d f).length=660 := by
  rw [script]
  split
  · exact Gate.length _
  rw [suffix]
  split
  · cases xor f (negative k) <;> rfl
  split
  · cases xor f (negative k) <;> rfl
  rw [Extra.after,List.length_append,List.length_append,Extra.length]
  rfl

variable {x : Row} {ys : List Nat} {a b f : Bool}

theorem execute {k : Nat} {d : Bool} (h : Held x (script k d f++ys) 690 (wide a b)) :
    let z := write k d a b
    run (frame x 51) 8 11=a ∧ frame x 579 517=z ∧
    Held (frame x 660) ys 690 (wide b z) := by
  rw [script] at h
  dsimp only
  rw [write]
  by_cases l : k<16
  · rw [if_pos l] at h ⊢
    exact Gate.generated h
  rw [if_neg l] at h ⊢
  rw [suffix] at h
  have cancel : xor (xor d f) (xor f (negative k))=xor d (negative k) :=
    (show ∀u v w : Bool,xor (xor u v) (xor v w)=xor u w by decide) _ _ _
  by_cases s : k<18
  · rw [if_pos s] at h ⊢
    obtain ⟨e,_,p,q⟩ := Stream.accept (m:=.front) h
    rw [Stream.output,cancel] at p q
    exact ⟨e,p,q⟩
  rw [if_neg s] at h ⊢
  by_cases m : k<32
  · rw [if_pos m] at h ⊢
    obtain ⟨e,_,p,q⟩ := slot h
    rw [cancel] at p q
    exact ⟨e,p,q⟩
  rw [if_neg m] at h ⊢
  obtain ⟨e,_,p,q⟩ := Extra.slot h
  rw [cancel] at p q
  exact ⟨e,p,q⟩

end Rule30.DrumEast.Lamp.Branch
