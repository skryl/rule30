import Rule30.BobbinRelayRailTwentyThreeStrikeTurn

/-! The raw primary operands alone carry all the initial data, even after the exceptional writes. Every time slice is triangular in the input coordinates, with coefficient one on the diagonal. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def pins (k t : Nat) (a : Data) : Data := fun i => sample (active k a) i t 0
def mask (k t : Nat) (a : Data) (i : Nat) := pins k t a i ^^ a i

variable {k t i j n : Nat} {a b : Data}

theorem start (k : Nat) (a : Data) (i : Nat) : pins k 0 a i=a i := by
  have p : pins k 0 a i=idle a (pin i) := by
    rw [pins,sample,Ruler.origin,Int.add_zero]
    exact same _ _ _ (by unfold pin;omega)
  have z := readout 0 a i 0
  rw [wordAt,show 23*0=0 by rfl,Rule30.run,Int.natCast_zero,Int.add_zero] at z
  refine p.trans ?_
  rw [idle,pin,show -372*(i:Int)-5=0-372*↑i-5 by omega,z]
  unfold phase
  cases (a i) <;> rfl

theorem stepPins (k t : Nat) (a : Data) (i : Nat) :
    pins k (t+1) a i=(pins k t a i ^^ toggle (active k a) i t) :=
  (write _ _ _).1

theorem stepMask (k t : Nat) (a : Data) (i : Nat) :
    mask k (t+1) a i=(mask k t a i ^^ toggle (active k a) i t) := by
  rw [mask,mask,stepPins]
  exact (show ∀p q r : Bool, ((p ^^ q) ^^ r)=((p ^^ r) ^^ q) by decide) _ _ _

theorem triangular (k t : Nat) (h : ∀j<i,a j=b j) :
    mask k t a i=mask k t b i := by
  induction t with
  | zero =>
    rw [mask,mask,start,start]
    exact (show ∀p q : Bool,(p ^^ p)=(q ^^ q) by decide) _ _
  | succ t ih =>
    rw [stepMask,stepMask,ih,toggle,toggle,independent t (activated k h)]

theorem formula (k t : Nat) (a : Data) (i : Nat) :
    pins k t a i=(a i ^^ mask k t a i) :=
  (show ∀p q : Bool,p=(q ^^ (p ^^ q)) by decide) _ _

theorem difference (k t : Nat) (h : ∀j<i,a j=b j) :
    (pins k t a i ^^ pins k t b i)=(a i ^^ b i) := by
  rw [formula,formula _ _ b,triangular k t h]
  exact (show ∀u v w : Bool, ((u ^^ w) ^^ (v ^^ w))=(u ^^ v) by decide) _ _ _

theorem preserve (k t : Nat) (h : ∀j<n,a j=b j) :
    ∀j<n,pins k t a j=pins k t b j := by
  intro j l
  rw [formula,formula _ _ b,triangular (b:=b) k t (fun d e => h d (by omega)),h j l]

theorem reflect (k t : Nat) (h : ∀j<n,pins k t a j=pins k t b j) : ∀j<n,a j=b j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro l
    have v := difference k t (a:=a) (b:=b) (i:=j) (fun d e => ih d e (by omega))
    rw [h _ l] at v
    exact (show ∀u v w : Bool,(u ^^ u)=(v ^^ w) → v=w by decide) _ _ _ v

theorem exactPrefix (k t n : Nat) (a b : Data) :
    (∀j<n,pins k t a j=pins k t b j) ↔ (∀j<n,a j=b j) :=
  ⟨reflect k t,preserve k t⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
