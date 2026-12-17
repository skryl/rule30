import Rule30.PentaTollSwiftWakeBinaryWest

/-!
A low carry passed by unequal high operands controls arbitrarily
high physical digits. The comparison works between two ordinary
inputs or after reversing only the generated carry on row one.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Binary
open Carrier Clock CounterSpread
open Split.Full (carry)
set_option Elab.async false
set_option maxHeartbeats 1600000

variable {a b c d e u v f : Bool}

theorem persists (q : a≠b) (r : c≠f) (d e u v : Bool) :
    Opposite (stage a b d e c) (stage a b u v f) 8 0 := by
  intro t _ h
  have l := (soleCarry a b d e u v c f).1.after t
  have whole : Agree 8 (ray (stage a b d e c) t) (ray (stage a b u v f) t) := by
    intro i k
    by_cases e : i=8
    · rwa [e]
    exact l i (by omega)
  have g := whole.after (4+4*t-t) 8 (by decide)
  rw [←Carrier.add,←Carrier.add,Nat.add_sub_of_le (by omega : t≤4+4*t),
    held,held] at g
  exact r ((show ∀ a b c f : Bool,a≠b → carry a b c=carry a b f → c=f by decide +kernel)
    a b c f q g)

def reaches (x y : Row) (n : Nat) :=
  let p := 2^(n+2)
  ∃ j k,n<j ∧ n<k ∧ 8<j ∧ 8<k ∧ Tap x p j ∧ Tap y p k ∧
    Recurs x y p j k (max ((j-1)*p) ((k-1)*p))

theorem transfer (q : a≠b) (r : c≠f) (d e u v : Bool) (n : Nat) :
    reaches (stage a b d e c) (stage a b u v f) n := by
  have m := (load a b d e c).1
  have z := (load a b u v f).1
  have p := Nat.two_pow_pos (n+2)
  obtain ⟨j,h⟩ := m.clocks p
  obtain ⟨k,g⟩ := z.clocks p
  have w : 2+2 ∣ 2^(n+2) := ⟨2^n,by rw [Nat.pow_add,Nat.mul_comm]⟩
  have i := (stored _ _ _ _ _).before h w
  have l := (stored _ _ _ _ _).before g w
  have h1 := Split.farther m h
  have g1 := Split.farther z g
  refine ⟨j,k,by omega,by omega,i,l,h,g,?_⟩
  have s := CounterSpread.actual m z h g p (persists q r d e u v) (by omega)
  rwa [Nat.zero_max] at s

theorem genuine (q : a≠b) (r : (d && e)≠(u && v)) (n : Nat) :
    reaches (ray (seed a b d e) 1) (ray (seed a b u v) 1) n := by
  rw [←native,←native]
  exact transfer q r d e u v n

theorem diagnosticTransfer (q : a≠b) (d e : Bool) (n : Nat) :
    let x := ray (seed a b d e) 1
    reaches x (Stream.flip x 8) n := by
  have r : (d && e)≠ !(d && e) := by cases d <;> cases e <;> decide
  have g := transfer q r d e d e n
  rw [flip,native] at g
  exact g

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate.Binary
