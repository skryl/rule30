import Rule30.CompassBellDecode

/-!
An external reader of the moving row. It measures the support once
per instruction. The first-clearance probe operates on the lower
register. A raw head bit chooses whether to extend. The alarm port
is the physical NOR gate, evaluated one tick after the launch.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Bell
open Pulse (Word)
open Plan (Target)
open HeadPilot (q)
open Span (Report Reader width covers position)

abbrev Decoder := Nat → Target

def inspect (table : Decoder) (B : Nat) (x : Row) : Report :=
  if x 2 then ⟨0,true,gate x⟩ else
    let W := width x B
    let j := position W 32/6
    let (n,z) := endData (Span.content W 32)
    let p := table z
    let a := pop x j
    let v := if x 15 then p.prog.rules (phase p j) else []
    let e := gain p z (j+n) (q.after x a 2) v
    ⟨32*(a+e),false,gate x⟩

def emit (p : Target) (j : Nat) (b : Bool) : Word :=
  if b then p.prog.rules (phase p j) else []

def elapsed (p : Target) (z j : Nat) (b : Bool) (w : Word) :=
  skip p j b w+gain p z (j+1+w.length) w.isEmpty (emit p j b)

variable (p : Target) (z j : Nat) (b : Bool) (w : Word)

theorem complete :
    launch p z j (b::w)+elapsed p z j b w=
      launch p z (j+1) (w++emit p j b) := by
  rw [elapsed,←Nat.add_assoc,endpoint,added]

theorem progress : 0<elapsed p z j b w :=
  Nat.add_pos_left (range p j b w).1 _

theorem result :
    q.after (row p z j (b::w)) (elapsed p z j b w)=row p z (j+1) (w++emit p j b) := by
  rw [elapsed,q.plus,advance,addedRow]

theorem event {B : Nat} {table : Decoder} (u : table z=p)
    (h : covers (row p z j (b::w)) B) :
    inspect table B (row p z j (b::w))=
      ⟨32*elapsed p z j b w,false,gate (row p z j (b::w))⟩ := by
  rw [inspect,empty,List.isEmpty_cons,if_neg (by decide)]
  dsimp only
  rw [address p z j _ h,Nat.mul_div_cancel_left _ (by decide),content p z j _ h,boundary]
  dsimp only
  rw [u,popped,head,advance,empty,List.length_cons,show j+(w.length+1)=j+1+w.length by omega]
  rfl

theorem vacant {table : Decoder} (B : Nat) :
    inspect table B (row p z j [])=⟨0,true,gate (row p z j [])⟩ := by
  rw [inspect,empty,List.isEmpty_nil,if_pos rfl]

theorem triggered (table : Decoder) (B : Nat) (x : Row) :
    (inspect table B x).alarm=gate x := by
  unfold inspect
  split <;> rfl

end Rule30.Rotor.Front.Pair.Compass.Bell
