import Rule30.CompassBellCrestSelectorSlot

/-!
A second receiver for the same population pulse. Its first
selected bit drives a fresh two-entry lookup on the next tick.
The second instruction occupies just two additional sites.
-/
namespace Rule30.HiddenTile.Selector.Next
open Ruler (frame)

def upper (a b s : Bool) : Nat :=
  match a,b,s with
  | false,false,false => 0x38dceb593761
  | false,false,true => 0x38dceb59376c
  | true,false,false => 0x394a7ef27ba9
  | true,false,true => 0x394a7ef27bff
  | false,true,false => 0x59568a7c0413
  | false,true,true => 0x59568a7c05d6
  | true,true,false => 0x594a1fe9b6f0
  | true,true,true => 0x594a1fe9b68e

def order (a b s : Bool) : Nat :=
  match a,b,s with
  | false,false,false => 75
  | false,false,true => 225
  | true,false,false => 228
  | true,false,true => 78
  | false,true,false => 78
  | false,true,true => 228
  | true,true,false => 225
  | true,true,true => 180

def instruction (c d : Bool) := (!d).toNat+2*((!d) ^^ c).toNat
def word (a b c d s : Bool) :=
  4*upper a b s+((order a b s >>> (2*instruction c d))%4)
def result (a b c d s : Bool) := 4*(action a b s).toNat+instruction c d
def answer (a b c d s : Bool) := action c d (action a b s)

def finish (k v bits target : Nat) :=
  let u := Turn.path (k,v) 43
  decide (bits≤u.1 ∧ u.2%2^bits=target)

def check (bits target : Nat) : Nat → Nat → Nat → Bool
  | 0,k,v => finish k v bits target
  | fuel+1,k,v => finish k v bits target ||
      (check bits target fuel (k+1) (v%2^k) &&
        check bits target fuel (k+1) (2^k+v%2^k))

theorem success {x : Row} {j : Int} {k v bits target : Nat}
    (g : Strip x j k v) (e : finish k v bits target=true) :
    Strip (frame x 43) j bits target := by
  have h : Turn.Present x j 0 (k,v) := by unfold Turn.Present;rw [Ruler.origin];exact g
  have p := Turn.pathStep h 43
  rw [finish,decide_eq_true_eq] at e
  exact (show Strip (frame x 43) j _ _ from p).trim e.1 e.2

theorem sound {x : Row} {j : Int} {k v f bits target : Nat}
    (g : Strip x j k v) (e : check bits target f k v=true) :
    Strip (frame x 43) j bits target := by
  induction f generalizing k v with
  | zero => exact success g e
  | succ f ih =>
    rw [check,Bool.or_eq_true,Bool.and_eq_true] at e
    rcases e with a|⟨l,r⟩
    · exact success g a
    exact g.branch.elim (fun h => ih h l) (fun h => ih h r)

def tips : List Nat := [0xad4,0x2ad4,0xaad4,0xead4,0x10ad4,0x12ad4,0x1aad4,
  0x1ead4,0x2aad4,0x30ad4,0x32ad4,0x40ad4,0x42ad4,0x4ead4,0x50ad4,0x52ad4,
  0x62ad4,0x6aad4,0x6ead4,0x70ad4]

theorem possible : ∀i : Fin Pace.seam.count,
    19≤Pace.seam.width i.val ∧ Pace.seam.value i.val%2^19∈tips := by decide +kernel

theorem readers : ∀a b c d s, (word a b c d s).testBit 4=s ∧
    (word a b c d s).testBit 30=a ∧ (word a b c d s).testBit 48=b := by decide +kernel

theorem outputs : ∀a b c d s, (result a b c d s).testBit 2=action a b s ∧
    (result a b c d s).testBit 0=(!d) ∧
    (result a b c d s).testBit 1=((!d) ^^ c) := by decide +kernel

theorem small : ∀a b c d s,word a b c d s<2^49 := by decide +kernel

def safe (a b : Bool) := ∀c d s,tips.all
  (fun u => check 3 (result a b c d s) 9 68 (2^49*u+word a b c d s))=true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 45000000 in
theorem checked (a b : Bool) : safe a b := by
  cases a <;> cases b <;> unfold safe <;> decide +kernel

end Rule30.HiddenTile.Selector.Next
