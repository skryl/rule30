import Rule30.BobbinRelayRailTwinQuartetPinSlot

/-! Logical action at the end of a binary slot. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
set_option Elab.async false
set_option maxHeartbeats 2600000

def act : Bool → Label → Label
  | false,.a => .c
  | false,.b => .a
  | true,.a => .a
  | true,.b => .c
  | _,.c => .d
  | _,.d => .b

theorem via (b : Bool) (j : Label) :
    label last (next (exchange b j))=act b j := by cases b <;> cases j <;> rfl

theorem table :
    (act false .a,act false .b,act false .c,act false .d)=(.c,.a,.d,.b) ∧
    (act true .a,act true .b,act true .c,act true .d)=(.a,.c,.d,.b) := ⟨rfl,rfl⟩

def eval (f : Bits) (j : Label) : Nat → Label
  | 0 => j
  | k+1 => act (f k) (eval f j k)

theorem offset (f : Bits) (j : Label) (k d : Nat) :
    eval f j (k+d)=eval (fun r => f (k+r)) (eval f j k) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [←Nat.add_assoc,eval,eval,ih]

theorem same {f g : Bits} (i : Label) (d : Nat) (h : ∀r<d,f r=g r) :
    eval f i d=eval g i d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [eval,eval,h d (by omega),ih (fun _ l=>h _ (by omega))]

def init (y : Bool) : Bits := fun i => if i%2=0 then y else false

theorem startup (x y : Bool) :
    eval (init y) (input x false) 4=input x y := by
  cases x <;> cases y <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
