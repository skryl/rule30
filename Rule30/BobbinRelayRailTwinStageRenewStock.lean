import Rule30.BobbinRelayRailTwinStageRenewPeriod
import Rule30.BobbinRelayRailTwinStageCycle

/-!
Compile a stream of unary instructions independently of the register.
The current operand is generated at an ordinary AND contact. The same
loaded program can also follow any other row with one live operand bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Renew
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

abbrev Program := Nat → Op

theorem localLoad (o : Op) (k : Nat) {a b : Tape} {n : Nat}
    (h : ∀i<n,a i=b i) : ∀i<n+1,load o k a i=load o k b i := by
  have t := Zero.Cycle.undo h (train pulse [] (159*k))
  have r := Zero.Cycle.undo (Zero.Cycle.copy t 3493 Turn.after k) (pulse.take 4)
  exact fun i hi => Flip.Reset.joinLocal r o.word.testBit 19 i (by omega)

def finite (f : Program) (k j : Nat) : Nat → Tape
  | 0 => fun _ => false
  | r+1 => load (f j) k (finite f k (j+1) r)

def stock (f : Program) (k j : Nat) : Tape := fun i => finite f k j (i+1) i

theorem stable (f : Program) (k j d m i : Nat) (l : i<d) (h : d≤m) :
    finite f k j d i=finite f k j m i := by
  induction d generalizing m i j with
  | zero => omega
  | succ d ih =>
    cases m with
    | zero => omega
    | succ m => exact localLoad _ _ (n:=d) (fun r hr => ih _ _ _ hr (by omega)) _ l

theorem expose (f : Program) (k j : Nat) :
    stock f k j=load (f j) k (stock f k (j+1)) := by
  funext i
  change finite f k j (i+1) i=_
  exact localLoad _ _ (n:=i) (fun r hr =>
    (stable f k (j+1) (r+1) i r (by omega) hr).symm) i (by omega)

theorem equal {f g : Program} {j m : Nat} (h : ∀i,f (j+i)=g (m+i)) (k : Nat) :
    stock f k j=stock g k m := by
  have eq (d : Nat) : finite f k j d=finite g k m d := by
    induction d generalizing j m with
    | zero => rfl
    | succ d ih =>
      have z := ih (j:=j+1) (m:=m+1) (fun i => by rw [Nat.add_assoc,Nat.add_assoc];exact h _)
      rw [finite,finite,z,show f j=g m from h 0]
  funext i;exact congrFun (eq (i+1)) i

def value (f : Program) (b : Bool) : Nat → Bool
  | 0 => b
  | j+1 => (f j).eval (value f b j)

def time (k j : Nat) := 1+ticks k*j
def ray (k j : Nat) := 2+span k*j
def site (k j : Nat) : Int := ↑(time k j)-↑(ray k j)
def header (p q : Bool) : Nat := 4+(!p).toNat+2*(!q).toNat
def source (p q : Bool) (f : Program) (k : Nat) :=
  Rec.concat (header p q).testBit 3 (Repeat.unscan [hot] (stock f k 0))

theorem pins (p q : Bool) (f : Program) (k : Nat) :
    source p q f k 0=(!p) ∧ source p q f k 1=(!q) ∧
    drop (source p q f k) 2=drop (source true true f k) 2 := by
  refine ⟨?_,?_,?_⟩
  · cases p <;> cases q <;> rfl
  · cases p <;> cases q <;> rfl
  funext i
  cases i with
  | zero => cases p <;> cases q <;> rfl
  | succ i => rw [drop,drop,source,source,Rec.concat,Rec.concat,if_neg (by omega),if_neg (by omega)]

theorem entry (p q : Bool) (f : Program) (k : Nat) :
    steps (source p q f k) 1 2=(p && q) ∧
    drop (steps (source p q f k) 1) 3=stock f k 0 := by
  have h : trace (steps (source p q f k) 1) 3 1=[hot] := by
    rw [show (3:Nat)=1+2 by decide,trace]
    change [state (push (source p q f k)) (1+2)]=_
    rw [Growth.decode]
    cases p <;> cases q <;> rfl
  refine ⟨by cases p <;> cases q <;> rfl,?_⟩
  rw [Repeat.before,h,source,Rec.tail,Repeat.packed]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Renew
