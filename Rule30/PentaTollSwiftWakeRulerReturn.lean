import Rule30.PentaTollSwiftWakeRulerAlarm

/-!
Each visit includes the generating update, its sum input and the
unchanged spatial guard. The four facts here hold on the unedited
Rule 30 orbit at every visit of each packet.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
open Ruler
set_option Elab.async false
set_option maxHeartbeats 1600000

def before (i m : Nat) := 2^(depth i)*(2*m+1)+1
def center (i m : Nat) := ↑(before i m)+1-(↑(depth i):Int)
def positionAt (w : List Inputs) (i m : Nat) := run (seed (data w)) (before i m)
def guard (x : Row) (j : Int) := x (j+5)=false ∧ x (j+6)=false ∧ x (j+7)=true

variable {w : List Inputs} {i m : Nat} {p : Inputs}

theorem spacing (i m : Nat) : before i m+1=date (depth i) m := by
  unfold before date;omega

theorem visited (i m : Nat) : path (date (depth i) m)=center i m := by
  rw [location,center,←spacing,Int.natCast_add,Int.natCast_one]

theorem inputAgain (h : w[i]?=some p) (m : Nat) :
    let y := positionAt w i m
    let j := center i m
    y (j+1)=p.sum ∧ y j= !(p.a || p.b) ∧ y (j-1)= !p.c := by
  have e : data w i=some p := by rw [entry,h]
  obtain ⟨s,g,c⟩ := generated e
  have a (j : Int) (l : -1≤j) :
      positionAt w i m (center i m+j)=slot (seed (data w)) 1 (address i-1-j) := by
    have q := repeated (clear w) (depth i) (2*m+1) 1 (address i-1-j)
      (by rw [addr];omega)
    rw [slot,frame,← show before i m=2^(depth i)*(2*m+1)+1 from rfl] at q
    rw [positionAt,show center i m+j= -(address i-1-j)+↑(before i m) by
      unfold center;rw [addr];omega,q]
  dsimp only
  rw [a 1 (by decide),show address i-1-1=address i-2 by omega,s,
    show center i m-1=center i m+(-1) by omega,a (-1) (by decide),
    show address i-1-(-1)=address i by omega,c]
  have b := a 0 (by decide)
  rw [Int.add_zero,Int.sub_zero,g] at b
  exact ⟨rfl,b,rfl⟩

theorem written (h : w[i]?=some p) (m : Nat) :
    run (positionAt w i m) 1 (center i m)=p.out := by
  have e : data w i=some p := by rw [entry,h]
  have q := repeated (clear w) (depth i) (2*m+1) 2 (address i) (by rw [addr];omega)
  rw [controlled e,slot,frame,←show date (depth i) m=2^(depth i)*(2*m+1)+2 from rfl,
    ←spacing] at q
  rw [positionAt,←run_add,show center i m= -(address i)+↑(before i m+1:Nat) by
    unfold center;rw [addr];omega,q]

theorem tagged (h : w[i]?=some p) (m : Nat) :
    guard (run (positionAt w i m) 1) (center i m) := by
  have e : data w i=some p := by rw [entry,h]
  obtain ⟨d,a,b,_⟩ := strip (data w) i
  rw [e] at d
  have r (u : Int) (l : 0≤u) : run (positionAt w i m) 1 (center i m+u)=
      result (data w) (address i-u) := by
    have q := repeated (clear w) (depth i) (2*m+1) 2 (address i-u) (by rw [addr];omega)
    rw [slot,frame,←show date (depth i) m=2^(depth i)*(2*m+1)+2 from rfl,←spacing] at q
    rw [positionAt,←run_add,show center i m+u= -(address i-u)+↑(before i m+1:Nat) by
      unfold center;rw [addr];omega,q]
    rfl
  rw [guard,r 5 (by decide),r 6 (by decide),r 7 (by decide),address,
    show 12*↑i+11-5=(12: Int)*↑i+6 by omega,show 12*↑i+11-6=(12: Int)*↑i+5 by omega,
    show 12*↑i+11-7=(12: Int)*↑i+4 by omega,b,a,d]
  exact ⟨rfl,rfl,rfl⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.ArrayGate
