import Rule30.DoubleRelayKillPinPort
import Rule30.DoubleRelayRenewReach

/-!
One packet per Fresh slot. A nonempty round keeps all four pairs
distinct. The payload phase sends its unique high pair to label
two, keeping label zero reserved exclusively for actual exhaustion.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
set_option Elab.async false

structure Wire where
  reverse : Bool
  left : Bool
  right : Bool

def Wire.send (w : Wire) (z : Bits) : Bits :=
  let y := if w.reverse then swap z else z
  (y.1 ^^ w.left,y.2 ^^ w.right)

def Wire.read (w : Wire) (y : Bits) : Bits :=
  let z := (y.1 ^^ w.left,y.2 ^^ w.right)
  if w.reverse then swap z else z

theorem Wire.restore (w : Wire) (z : Bits) : w.read (w.send z)=z := by
  cases w;cases z;decide +revert +kernel

def straight : Wire := ⟨false,false,false⟩
def back : Wire := ⟨true,false,false⟩
def orient (r c : Bool) : Wire := ⟨r,c,false⟩
def tie (z : Bits) : Wire := ⟨false,!z.1,!z.2⟩

def wire (d : Word) (i : Nat) : Wire :=
  if i<6 then orient (decide (3≤i)) (decide (i=0 ∨ i=1 ∨ i=4)) else
  if i<4*d.length+6 then
    let j := (i-6)/4
    let v := (i-6)%4
    if v=1 then orient false (bit d j) else if v=3 then back else straight
  else if i<4*d.length+10 then
    if i=4*d.length+8 then back else straight
  else tie (target (i-(4*d.length+10)))

def send (w : Wire) : Option Bits → State
  | none => 0
  | some z => pack (w.send z)

def read (w : Wire) (q : State) := if q=0 then none else some (w.read (unpack q))

theorem inverse (w : Wire) (y : Option Bits) : read w (send w y)=y := by
  cases y with
  | none => rfl
  | some z => rw [send,read,if_neg (nonzero _),unpacked,Wire.restore]

theorem zero (w : Wire) (y : Option Bits) : send w y=0 ↔ y=none := by
  cases y <;> simp [send,nonzero]

theorem tied (y z : Bits) : send (tie y) (some z)=2 ↔ z=y := by
  cases y;cases z;decide +revert +kernel

def entry := orient false true
theorem opened (d : Word) : wire d 0=entry := rfl

def instruction (d : Word) (f : Renew.Route) (i : Nat) (q : State) :=
  let y := read (wire d i) q
  if i+1=turns d then send entry (y.bind f) else send (wire d (i+1)) y

theorem closing (d : Word) (f : Renew.Route) (i : Nat) (l : i+1=turns d) (y : Option Bits) :
    instruction d f i (send (wire d i) y)=send entry (y.bind f) := by
  rw [instruction,inverse,if_pos l]

theorem advancing (d : Word) (f : Renew.Route) (i : Nat) (l : i+1<turns d) (y : Option Bits) :
    instruction d f i (send (wire d i) y)=send (wire d (i+1)) y := by
  rw [instruction,inverse,if_neg (by omega)]

theorem silent (d : Word) (f : Renew.Route) (i : Nat) : instruction d f i 0=0 := by
  simp [instruction,read,send]

theorem across (d : Word) (j u : Nat) (h : j<d.length) (l : u<4) :
    wire d (4*j+6+u)=if u=1 then orient false (bit d j) else if u=3 then back else straight := by
  rw [wire,if_neg (by omega),if_pos (by omega),
    show (4*j+6+u-6)/4=j by omega,show (4*j+6+u-6)%4=u by omega]

theorem held (d : Word) (p : Nat) (l : p≤d.length) : wire d (4*p+6)=straight := by
  by_cases e : p<d.length
  · exact across _ _ 0 e (by decide)
  rw [wire,if_neg (by omega),if_neg (by omega),if_pos (by omega),if_neg (by omega)]

theorem returnAt (d : Word) (i : Nat) (l : i<3) :
    wire d (resume d+i)=if i=1 then back else straight := by
  unfold resume
  rw [wire,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
  split <;> split <;> first | rfl | omega

theorem emitting (d : Word) (i : Nat) :
    wire d (resume d+3+i)=tie (target i) := by
  unfold resume
  rw [wire,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    show 4*d.length+7+3+i-(4*d.length+10)=i by omega]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin
