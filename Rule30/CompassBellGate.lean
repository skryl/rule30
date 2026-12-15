import Rule30.CompassBellWord

/-!
The two complements are adjacent. Ray nine computes their NOR
one tick later. No program-size-dependent ray or delay occurs
in any of these output lines.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Bell
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open HeadPilot (live)

def gate (x : Row) := frame x 1 9

def Display (x : Row) (a : Bool) (h : Option Bool) : Prop :=
  let bit := decide (h=some true)
  let mark := a && h.isSome
  x 2=decide (h=none) ∧ x 4=decide (h=some false) ∧
  x 15=bit ∧ x 29=mark ∧ x 24=(mark && bit) ∧
  x 9=true ∧ x 10=(!bit) ∧ x 11=(!mark)

def screen (s : Nat) : Row :=
  fun i => (Packet.evolve HeadPilot.word ((32*s+1)%26)).testBit i.toNat

theorem tested (a : Bool) (h : Option Bool) :
    Display (screen (label a h)) a h := by
  unfold Display
  cases h with
  | none => decide +revert +kernel
  | some b => decide +revert +kernel

theorem atRay (s i : Nat) (e : i<150) : live s (↑i)=screen (s%13) (↑i) := by
  rw [live,HeadPilot.upper _ _ e,screen,show (↑i:Int).toNat=i from rfl,
    show (32*s+1)%26=(32*(s%13)+1)%26 by omega]

theorem display (p : Target) (z j : Nat) (w : Word) :
    Display (row p z j w) (armed p j) w.head? := by
  let s := launch p z j w
  have r (i : Int) (h : 0≤i) (e : i<150) :
      row p z j w i = screen (label (armed p j) w.head?) i := by
    have g := atRay s i.toNat (by omega)
    rw [Int.toNat_of_nonneg h,show s%13=_ from residue p z j w] at g
    exact g
  unfold Display
  dsimp only
  rw [r 2 (by decide) (by decide),r 4 (by decide) (by decide),
    r 15 (by decide) (by decide),r 29 (by decide) (by decide),
    r 24 (by decide) (by decide),r 9 (by decide) (by decide),
    r 10 (by decide) (by decide),r 11 (by decide) (by decide)]
  exact tested _ _

theorem evaluate {x : Row} {a : Bool} {h : Option Bool} (d : Display x a h) :
    gate x=(a && decide (h=some true)) := by
  obtain ⟨_,_,_,_,_,i,l,r⟩ := d
  rw [gate,show 1=0+1 from rfl,HeadPilot.tick,Ruler.origin]
  change localRule (x 9) (x 10) (x 11)=_
  rw [i,l,r]
  cases h with
  | none => cases a <;> rfl
  | some b => cases b <;> cases a <;> rfl

theorem pulse (p : Target) (z j : Nat) (w : Word) :
    gate (row p z j w)=true ↔ phase p j=p.mark ∧ w.head?=some true := by
  rw [evaluate (display ..),armed,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]

end Rule30.Rotor.Front.Pair.Compass.Bell
