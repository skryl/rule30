import Rule30.QuickStopTripwireWindowTable

/-! Two consecutive writes of 11 imply a specific prefix on the
first write. Six small changes to this prefix force a delayed stop. -/
namespace Rule30.Quick.Stop.Free.Tripwire.Window

def normal : Nat := 2*0x2432328e+1

def mask (m : Fin 6) : Nat :=
  match m.val with
  | 0 => 3
  | 1 => 6
  | 2 => 8
  | 3 => 10
  | 4 => 22
  | _ => 26

def packet (m : Fin 6) := normal ^^^ (mask m <<< 26)

def limit (b : Bool) := if b then 76 else 22
def edge (t : Nat) := if t<5 then 31 else 30

def visible (k : Nat) : Slot :=
  match k with
  | 0 | 2 => .one
  | 1 => .eleven
  | 3 => .ten
  | 4 => .zero
  | _ => .vacant

set_option maxRecDepth 15000
set_option maxHeartbeats 42000000
set_option Elab.async false

theorem propagation (b : Bool) : ∀t : Fin (limit b),
    let n := t.val
    let d := frame b (n+1)
    Pass (field n 1) (frame b n) d (edges b n) ∧
    d.width≤32 ∧ (b=true → d.width≤edge (n+1)+1) := by
  cases b <;> decide +kernel

theorem cover : ∀i : Fin (start .eleven).size,
    let z := (start .eleven).get i.val
    let a := frame false 0
    let j := Lifetime.index branch i.val
    z%2^31=normal ∨ (a.width=32 ∧ j<a.size ∧ a.get j=z) := by
  decide +kernel

theorem obstruction : ∀i : Fin (frame false 22).size,
    let z := (frame false 22).get i.val
    fits (frame false 22).width z ∧ target (bits z)≠.eleven := by
  decide +kernel

theorem entrance : ∀m : Fin 6, ∀b : Bool,
    let i := [2,3,5,4,0,1][m.val]! + 6*b.toNat
    (frame true 0).width=32 ∧ i<(frame true 0).size ∧
      (frame true 0).get i=Stop.entry 31 (packet m) b := by
  decide +kernel

theorem tape : ∀k : Fin 6, ∀i : Fin (frame true (11*k.val)).size,
    let a := frame true (11*k.val)
    let z := a.get i.val
    fits a.width z ∧ state (bits z)=visible k.val ∧
      (k.val=0 → target (bits z)=.eleven) ∧ (k.val=2 → target (bits z)=.ten) := by
  decide +kernel

theorem rhythm : ∀t : Fin 77, ∀i : Fin (frame true t.val).size,
    let a := frame true t.val
    4≤a.width ∧ (a.get i.val).testBit 3=(if t.val=76 then true else idle t.val) := by
  decide +kernel

end Rule30.Quick.Stop.Free.Tripwire.Window
