import Rule30.CompassTrestleAlarm

/-!
One local lane with three marker positions in half-sites.
Markers test just the fixed origin. A rotation permutes roles.
The shade and the mode are finite control.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Trident

open Trestle (twice)

structure Bank where
  x : Int
  y : Int
  z : Int
  shade : Fin 7
  high : Bool

def west (v : Bank) : Bank :=
  let r := v.x-1
  let s := v.y+(if v.high then 2 else 1)
  if r=0 then ⟨s,r,v.z,twice v.shade,true⟩ else ⟨r,s,v.z,v.shade,v.high⟩

def approach (e : Bool) (v : Bank) : Bank :=
  ⟨v.x-1,v.y+(if v.high then 1 else 0),v.z+(if e then 2 else 1),v.shade,v.high⟩

def land (e : Bool) (v : Bank) : Bank :=
  ⟨v.x+1,v.y-1,v.z+(if e then 1 else 0),v.shade,false⟩

def arm (v : Bank) : Bank := {v with high:=false}

def rotate (e : Bool) (v : Bank) : Bank :=
  ⟨v.z,v.x,v.y,if e then twice v.shade else v.shade,false⟩

theorem speed (x v : Int) (a : -2≤v) (b : v≤2) :
    -1≤(x+v)/2-x/2 ∧ (x+v)/2-x/2≤1 ∧
    0≤(x+v)%2 ∧ (x+v)%2<2 := by omega

theorem update (x v : Int) :
    (x+v)/2=x/2+((x%2+v)/2) ∧ (x+v)%2=(x%2+v)%2 := by omega

theorem origin (x : Int) : x=0 ↔ x/2=0 ∧ x%2=0 := by omega

def initial (d : Nat) : Bank := ⟨Queue.budget d 1,0,0,⟨1,by decide⟩,false⟩


/-- The following coordinate equations occur only in the simulation proof. -/
def Fresh (v : Trestle.Bank) :=
  v.outwards=0 ∧ 0≤v.hand ∧ v.hand<v.inwards ∧ v.spare=3*v.hand-v.inwards

def Stable (v : Trestle.Bank) :=
  0≤v.inwards ∧ 0≤v.hand ∧ v.hand<v.inwards+v.outwards ∧
    v.spare=3*v.hand-(v.inwards+v.outwards)

def startAt (v : Trestle.Bank) (b : Bool) : Bank :=
  ⟨v.inwards-v.hand,if b then 2*v.hand-v.inwards else v.hand,v.outwards,v.shade,b⟩

def closeAt (v : Trestle.Bank) : Bank :=
  ⟨v.hand-v.inwards,v.inwards,v.outwards-v.hand+v.inwards,v.shade,false⟩

def pack (v : Trestle.Bank) := startAt v false

variable {v w : Trestle.Bank}

theorem init (d : Nat) :
    Fresh (Trestle.initialBank d) ∧ pack (Trestle.initialBank d)=initial d := by
  have z : 0<Queue.budget d 1 := Trestle.positive d 0
  rw [Trestle.starting]
  simp [Fresh,pack,startAt,initial,z]

theorem Fresh.stable (a : Fresh v) : Stable v := by
  unfold Fresh Stable at *
  omega

theorem Stable.east (a : Stable v) (r : v.inwards≠0) (e : Bool) :
    Stable (Trestle.east e v) := by
  cases e <;> simp [Stable,Trestle.east] at * <;> omega

theorem Stable.turn (a : Stable v) (r : v.inwards=0) (e : Bool) :
    Fresh (Trestle.turn e v) := by
  simp [Fresh,Stable,Trestle.turn] at *
  omega

theorem pack_injective (a : Fresh v) (b : Fresh w) (h : pack v=pack w) : v=w := by
  cases v
  cases w
  simp [Fresh,pack,startAt] at *
  obtain ⟨_,_,_,e⟩ := h
  refine ⟨by omega,by omega,by omega,by omega,e⟩

end Rule30.Rotor.Front.Pair.Compass.Trident
