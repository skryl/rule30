import Rule30.SuccinctBalanceIndex
import Rule30.SuccinctSeed

/-! The two independent inputs have an ordinary finite installation.
The 425314- and 35-site backgrounds are shared by every table, every
operand and both choices of the enable bit. -/
namespace Rule30.Succinct.Charge
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 3500

def margin (v : Word) := 425314*((v.width+28)/29)
def start (v : Word) : Int := -1-↑(margin v)
def spanOf (v w : Word) := margin v+size w+20
def ring (n : Nat) (f : Nat → Bool) (h : 0<n) : Period :=
  ⟨List.ofFn (fun i : Fin n => f i.val),by rw [List.length_ofFn];exact h⟩

theorem atRing (n : Nat) (f : Nat → Bool) (h : 0<n) (j : Nat) :
    (ring n f h).read j=f (j%n) := by
  simp [ring,Period.read,List.get_eq_getElem]

def westSide := ring 425314 (plate false) (by decide)
def eastSide := ring 35 (fun j => LampStop.Carrier29.east 0 (20+j)) (by decide)

def seed (v w : Word) (b : Bool) : Seed :=
  ⟨start v,.lit (List.ofFn (fun i : Fin (spanOf v w) => raw v w b (start v+↑i.val)))⟩

theorem limit (v : Word) : 14666*v.width≤margin v ∧ margin v≤14666*v.width+410648 := by
  unfold margin;omega

theorem leftBit (j : Nat) : westSide.read j=plate false (j%425314) := by
  exact atRing _ _ _ _

theorem rightBit (j : Nat) : eastSide.read j=LampStop.Carrier29.east 0 (20+j%35) := by
  rw [eastSide,atRing]

theorem spanSeed (v w : Word) (b : Bool) :
    (seed v w b).body.width=spanOf v w := by
  simp only [seed,Word.width,List.length_ofFn]

theorem same (v w : Word) (b : Bool) :
    (seed v w b).row westSide eastSide=raw v w b := by
  funext p
  have a := (limit v).1
  have s : (seed v w b).start=start v := rfl
  rw [Seed.row,s]
  split
  · rw [leftBit,((fixed v w b).1 p (by unfold start at *;omega)).1]
    congr 1
    unfold start margin at *
    omega
  simp only [spanSeed]
  split
  next l =>
    have h : start v+↑(p-start v).toNat=p := by omega
    simp only [seed,Word.bit,Word.lookup,List.getElem?_ofFn,dif_pos l,Option.getD_some,h]
  rw [rightBit,(fixed v w b).2 p (by unfold spanOf start at *;omega),Wall.eastern,
    LampStop.Carrier29.east,LampStop.Carrier29.east]
  congr 1
  unfold spanOf size start at *
  omega

end Rule30.Succinct.Charge
