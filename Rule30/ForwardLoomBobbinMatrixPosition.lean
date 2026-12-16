import Rule30.ForwardLoomBobbinMatrixTable

namespace Rule30.ForwardLoom.Bobbin.Matrix
open Rule30.HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)

def post (j : Nat) : Int := 533*↑j
def distance (j : Nat) (m : Mask) := 13*j+hops m
def station (j : Nat) (m : Mask) : Int := 41*↑(distance j m)
def date (j : Nat) (m : Mask) := time m+129*distance j m
def patch (j : Nat) (m : Mask) (i : Int) :=
  Stripe.base i ^^ (scatter m).testBit (i-post j).toNat
def model (j : Nat) (m : Mask) := lay (station j m) (phase m) (packet m)
def Event (x : Row) (j : Nat) (m : Mask) :=
  m≠0 ∧ ∀i,i≤post j+978 → x i=patch j m i

theorem missing (m : Mask) (i : Nat)
    (l : i<528 ∨ 573<i ∨ i=533 ∨ i≤41*hops m) : (scatter m).testBit i=false := by
  obtain ⟨a,_,b,_⟩ := geometry m
  have z : mark m 3=true → 528≠i := by intro g;have := b g;omega
  have f (v : Bool) (j : Nat) (d : v=true → j≠i) : (single v j).testBit i=false := by
    cases v with
    | false => simp [single]
    | true => simp [single,Nat.testBit_two_pow,d rfl]
  rw [scatter]
  simp only [Nat.testBit_xor,f _ 539 (by omega),f _ 553 (by omega),f _ 573 (by omega),
    f _ 528 z,f _ 541 (by omega)]
  rfl

theorem numbers (j : Nat) (m : Mask) :
    station j m=post j+41*↑(hops m) ∧ station j m+445≤post j+978 := by
  have := (geometry m).1
  unfold station post distance
  omega

theorem endStock (m : Mask) (j : Nat) : Lower Stripe.base (station j m) (phase m) := by
  have a := (geometry m).1
  have b := Stripe.furtherWest (Poll.intact 0 11 (j+1)) (13-hops m)
  rw [show (0:Int)+533*↑(j+1:Nat)-41*↑(13-hops m:Nat)=station j m by
    unfold station distance;omega] at b
  exact b.phase (by unfold phase;omega)

theorem stockAt (j : Nat) (i : Nat) (l : i<1066) :
    Stripe.base (post j+↑i)=stock.testBit i := by
  rw [reference ⟨i,l⟩,show post j+↑i=(0:Int)+533*↑(j+2:Nat)-↑(1066-i:Nat)
    by unfold post;omega]
  exact Poll.intact 0 11 (j+2) _

theorem aligned (j : Nat) (m : Mask) (i : Int) (l : i≤station j m+445) :
    model j m i=patch j m i := by
  obtain ⟨a,b⟩ := numbers j m
  by_cases u : i≤station j m
  · have s := missing m (i-post j).toNat (.inr (.inr (.inr (by omega))))
    rw [patch,s,Bool.xor_false]
    obtain ⟨z,rfl⟩ : ∃z : Nat,i=station j m-↑z := ⟨(station j m-i).toNat,by omega⟩
    rw [model,lower,endStock]
  obtain ⟨z,rfl⟩ : ∃z : Nat,i=station j m+1+↑z := ⟨(i-station j m-1).toNat,by omega⟩
  rw [model,Canal.upper,packet,Nat.testBit_shiftRight,block,Nat.testBit_xor,patch,
    show (station j m+1+↑z-post j).toNat=41*hops m+1+z by omega,
    show station j m+1+↑z=post j+↑(41*hops m+1+z:Nat) by omega,stockAt j _ (by omega)]


end Rule30.ForwardLoom.Bobbin.Matrix
