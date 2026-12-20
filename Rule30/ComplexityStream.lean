import Rule30.ComplexityUnsigned

/-!
Every prefix of one infinite stream is evaluated by the same orbit.
Only a single lattice of sites at spacing 9,586 carries variable bits.
For finitely many highs, all programs share the two exteriors.
-/
namespace Rule30.Complexity.Positive
open ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Pair.Prime
open Balanced (Control enabled relabel)
open Actions (Cell)
open Pulse.Five (Formula)
open Two.Barrington (Cycle target rank)
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
set_option Elab.async false
variable {α : Type}

namespace Stream

def gap (z : Int) := (-z).toNat-36

def row (a : Nat → Bool) : Row := fun z =>
  if -36<z then Finger.board [] z
  else if gap z%9586=6555 then a (gap z/9586)
  else Switch.load (Finger.block false) Switch.zero (gap z%9586)

def pin (j : Nat) : Int := -↑(6591+9586*j:Nat)

theorem literal (a : Nat → Bool) (j : Nat) : row a (pin j)=a j := by
  have q : gap (pin j)%9586=6555 := by unfold gap pin;omega
  have p : gap (pin j)/9586=j := by unfold gap pin;omega
  rw [row,if_neg (by unfold pin;omega),if_pos q,p]

theorem shared (a b : Nat → Bool) (z : Int) (h : ∀j,z≠pin j) :
    row a z=row b z := by
  rw [row,row]
  split
  · rfl
  split
  · have d := h (gap z/9586)
    unfold gap pin at *
    omega
  rfl

theorem tail (a : Nat → Bool) (z : Int) (e : a (gap z/9586)=false) :
    row a z=row (fun _=>false) z := by
  rw [row,row,e]

theorem periodic (z : Int) (l : z≤ -36) :
    row (fun _=>false) (z-9586)=row (fun _=>false) z := by
  have e : gap (z-9586)%9586=gap z%9586 := by unfold gap;omega
  rw [row,row,if_neg (by omega),if_neg (show ¬ -36<z by omega),e]

theorem agree (a : Nat → Bool) (v : List Bool) (z : Int)
    (h : ∀j (l : j<v.length),v[j]=a j) (l : -↑(36+9586*v.length:Nat)<z) :
    row a z=Finger.board v z := by
  by_cases b : -36<z
  · rw [row,if_pos b,Finger.header_fixed v z b]
  let j := gap z/9586
  have p : j<v.length := by unfold j gap;omega
  have r : v.take j++v[j]::v.drop (j+1)=v := by
    rw [List.getElem_cons_drop p,List.take_append_drop]
  have d : (v.take j).length=j := by rw [List.length_take,Nat.min_eq_left (by omega)]
  have s := Finger.segment (v.take j) (v.drop (j+1)) v[j] (gap z%9586) (by omega)
  rw [r,d,h j p,show -↑(36+9586*j+gap z%9586:Nat)=z by unfold j gap;omega] at s
  rw [row,if_neg b,s]

theorem every (a : Nat → Bool) (v : List Bool) (h : ∀j (l : j<v.length),v[j]=a j) :
    Rule30.run (row a) (12+6780*v.length) (-23-2806*↑v.length)=
      decide (Finger.result v 2=2) := by
  have p : Finger.point v= -23-2806*↑v.length := by unfold Finger.point Finger.ticks;omega
  rw [←Finger.physical,p]
  apply light_cone
  intro z l _
  exact agree a v z h (by omega)

def install (v : List Bool) : Nat → Bool := fun j => v[j]?.getD false

theorem finite (v : List Bool) (z : Int) (h : z≤ -↑(36+9586*v.length:Nat) ∨ 0<z) :
    row (install v) z=row (fun _=>false) z := by
  rcases h with l|l
  · apply tail
    rw [install,List.getElem?_eq_none (by unfold gap;omega)];rfl
  apply shared
  intro j
  unfold pin
  omega

theorem formula (f : Formula α) (a : α → Bool) :
    Rule30.run (row (install ((plan f).map (load a)))) (tick (plan f))
      (-23-2806*↑(plan f).length)=f.eval a := by
  let v := (plan f).map (load a)
  have e (j : Nat) (l : j<v.length) : v[j] = install v j := by
    rw [install,List.getElem?_eq_getElem l];rfl
  have ans := every (install v) v e
  have w : v.length=(plan f).length := List.length_map _
  rw [w] at ans
  exact ans.trans (answer f a)

end Stream
end Rule30.Complexity.Positive
