import Rule30.PentaTriggerGate

namespace Rule30.Penta.Trigger
open HiddenTile.Ivy.Fifo (Word line)
open ForwardLoom.Bobbin.Fifo (scan phase)
set_option Elab.async false
variable {P u v w a b i j : Tape} {q : Bool} {k n : Nat}

/-- When k reaches zero the next sweep writes the decision at phase
one. Earlier sweeps copy it at phase zero. -/
def destination (k : Nat) : Digit := if k=0 then 1 else 0

def back (u v : Tape) : Nat → Tape
  | 0 => key 1 0 (middle u v)
  | n+1 => key 0 (destination n) (back u v n)

def layer (q : Bool) (u v : Tape) (k : Nat) : State :=
  ⟨destination k,optional q 0 ++ back u v k⟩

def input (q : Bool) (u v : Tape) (k : Nat) : Word :=
  [q,false,false,false,false] ++ Binary.encode (back u v k) ++ (if k=0 then [false] else [])

theorem seed (q : Bool) (u v : Tape) (k : Nat) :
    scan 0 (input q u v k)=layer q u v k := by
  rw [input,scan.append,scan.append]
  have h : scan 0 [q,false,false,false,false]=⟨0,optional q 0⟩ := by cases q <;> rfl
  have f : (0+· : Digit → Digit)=id := by funext r;exact (by decide : ∀r : Digit, 0+r=r) r
  rw [h]
  simp only [ForwardLoom.Bobbin.Fifo.pre,Binary.scan_encode,f,List.map_id]
  cases k <;> simp [layer,destination,scan,ForwardLoom.Bobbin.Fifo.pre]

theorem first (u v : Tape) (k : Nat) : ∃t,back u v k=3::t := by
  induction k with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    obtain ⟨t,e⟩ := ih
    rw [back,e]
    exact ⟨_,rfl⟩

theorem one (P u v : Tape) (q : Bool) :
    turn P (layer q u v 0)=⟨0,load q u v⟩ := by
  change send P 1 (optional q 0 ++ key 1 0 (middle u v))=_
  have e : send P 1 (optional q 0)=⟨1,optional q 1⟩ := by cases q <;> rfl
  rw [send.append,e]
  simp [pre,load,unlock]

theorem step (P u v : Tape) (q : Bool) (k : Nat) :
    turn P (layer q u v (k+1))=layer q u v k := by
  have z : send P 0 (optional q 0)=⟨0,optional q 0⟩ := by cases q <;> rfl
  change send P 0 (optional q 0 ++ key 0 (destination k) (back u v k))=_
  rw [send.append,z]
  simp [pre,layer,unlock]

theorem progress (P u v : Tape) (q : Bool) (k n : Nat) :
    turns P (scan 0 (input q u v (k+n))) n=layer q u v k := by
  induction n generalizing k with
  | zero => exact seed ..
  | succ n ih =>
    rw [turns,show k+(n+1)=k+1+n by omega,ih,step]

theorem after (P u v : Tape) (q : Bool) (k : Nat) :
    turns P (scan 0 (input q u v k)) k=layer q u v 0 := by
  simpa only [Nat.zero_add] using progress P u v q 0 k

theorem reached (P u v : Tape) (q : Bool) (k : Nat) :
    turns P (scan 0 (input q u v k)) (k+5)=⟨0,if q then v else u⟩ := by
  have d : turns P (scan 0 (input q u v k)) (k+1)=⟨0,load q u v⟩ := by
    rw [turns,after,one]
  rw [show k+5=k+1+4 by omega,turns.add,d,fire]

theorem result (P u v : Tape) (q : Bool) (k : Nat) :
    (∃t,line (Binary.source P) (input q u v k) t=[]) ↔ drains P ⟨0,if q then v else u⟩ := by
  rw [Binary.halt,advance _ _ (k+5),reached]

end Rule30.Penta.Trigger
