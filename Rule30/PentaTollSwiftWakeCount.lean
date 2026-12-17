import Rule30.PentaTollSwiftWakeAdderResult

/-!
The intermediate phases of the half-adder are usable operations too.
At five-tick spacing, two raw digits count down modulo four. Each
turn emits the next upper digit and a zero flag side by side. The
flag is true precisely when the next two raw digits are both low.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder.Count
open Carrier
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 512

def beat (m : Nat) := 610+5*m
def value (a h : Bool) := a.toNat+2*h.toNat
def reg (x : Nat → Row) (t : Nat) := value (x t 91) (x t 114)

def Shape (x : Nat → Row) (t : Nat) :=
  let a := x t 91
  let h := x t 114
  x t 112=a ∧ x (t-1) 114=(!h) ∧ x (t+1) 114=(a ^^ h) ∧
  x (t+2) 114=(a ^^ h) ∧ x (t+5) 91=(!a) ∧ x (t+5) 114=(!(a ^^ h))

def Step (x : Nat → Row) (t : Nat) :=
  let a := x t 91
  let h := x t 114
  let n := !(a ^^ h)
  x t 112=a ∧ x t 113=false ∧ x (t+1) 114=(a ^^ h) ∧
  x (t+2) 115=true ∧ x (t+2) 116=n ∧ x (t+2) 117=h ∧
  x (t+3) 116=n ∧ x (t+3) 117=(a && !h) ∧
  x (t+5) 91=(!a) ∧ x (t+5) 114=x (t+3) 116 ∧
  reg x (t+5)=(reg x t+3)%4 ∧ (x (t+3) 117=true ↔ reg x (t+5)=0)

def raw (b c : Bool) (t : Nat) := atRay b c (610+(t-610)%20)

theorem compact (b c : Bool) (m : Nat) (l : 0<m) :
    let x := ray (input b c)
    let t := beat m
    Shape x t := by
  have finite : ∀ b c : Bool,∀ m : Fin 4,Shape (raw b c) (beat (m.val+4)) := by
    unfold Shape
    decide +kernel
  let u := beat (m%4+4)
  have z := finite b c ⟨m%4,by omega⟩
  change Shape (raw b c) u at z
  have g (i : Int) (v : -1≤i) (r : i≤5) (j : Int) (a : 0≤j) (e : j≤114) :
      ray (input b c) (↑(beat m)+i).toNat j=raw b c (↑u+i).toNat j := by
    unfold u beat raw
    rw [settled _ _ (by omega) (by omega) (by omega)]
    congr 2 <;> omega
  have p : ∀ k,k≤5 → ∀ j : Int,0≤j → j≤114 →
      ray (input b c) (beat m+k) j=raw b c (u+k) j := by
    intro k a j v e
    have w := g k (by omega) (by omega) j v e
    rwa [show (↑(beat m)+(↑k:Int)).toNat=beat m+k by omega,
      show (↑u+(↑k:Int)).toNat=u+k by omega] at w
  have same (j : Int) (v : 0≤j) (e : j≤114) :
      ray (input b c) (beat m) j=raw b c u j := p 0 (by decide) j v e
  have prev := g (-1) (by decide) (by decide) 114 (by decide) (by decide)
  rw [show (↑(beat m)+(-1:Int)).toNat=beat m-1 by omega,
    show (↑u+(-1:Int)).toNat=u-1 by omega] at prev
  dsimp only [Shape]
  rw [same _ (by decide) (by decide),same _ (by decide) (by decide),prev,
    same _ (by decide) (by decide)]
  repeat rw [p _ (by decide) _ (by decide) (by decide)]
  exact z

theorem initial (b c : Bool) : reg (ray (input b c)) 610=value b c := by
  obtain ⟨u,v,_⟩ := positions b c 0
  change ray (input b c) 610 91=b at u
  change ray (input b c) 610 114=c at v
  rw [reg,u,v]

theorem firstShape (b c : Bool) : Shape (ray (input b c)) 610 := by
  have g : ∀ b c : Bool,Shape (atRay b c) 610 := by unfold Shape;decide +kernel
  have z := g b c
  dsimp only [Shape] at z
  repeat rw [accurate _ _ _ _ (by decide) (by decide)] at z
  exact z

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder.Count
