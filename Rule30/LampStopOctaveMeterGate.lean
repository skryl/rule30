import Rule30.LampStopOctaveMeterEdit

/-!
An intermediate sign station. The incoming integer is a displacement
in units of 3060. At a fixed site, positive values first meet the low
rail. Zero hits its tip and negative values reach the following field.
The bit at that exact contact drives a differential delay. On ordinary
runs the paths then realign, preserving the signed integer.
-/
namespace Rule30.LampStop.Octave.Meter.Gate
open HiddenFollow.Phase
open Grid.Revisit.PhaseCounter.Delay
open Wander (Cmd space time value)
open Lookup (repeatBlock cycle)

def line (n : Nat) := repeatBlock (cycle true) n
def tip : List Cmd := [.bare,.op .invert,.bare,.op .hold]
def length (g : Nat) := 90*g+1
def turn (g : Nat) := line (90*g)++tip
def ramp (g : Nat) := clear++turn g
def endRail (g k : Nat) := field k++line (length g)
def gate (g : Nat) := ramp g++endRail g g

def width (g : Nat) := 4983+24708*length g+11940*g
def ticks (g : Nat) := 3742+18520*length g+8880*g
def gap (g : Nat) := 1241+3060*length g
def duration (d : Bool) := if d then 9226 else 9294

theorem line_cost (d : Bool) (n : Nat) :
    space (line n)=12354*n ∧ time d (line n)=duration d*n ∧ value d (line n)=d := by
  have h := ((Lookup.cycle_flight d true).repeat n)
  have b : space (line n)=12354*n := by
    rw [line,Watch.repeat_size,show space (cycle true)=12354 by rfl]
  refine ⟨b,?_,h.result⟩
  have a := h.distance
  rw [←line,b] at a
  cases d <;> simp [Lookup.stride,duration] at a ⊢ <;> omega

theorem line_more (m n : Nat) : line (m+n)=line m++line n := by
  unfold line
  induction m with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih => rw [Nat.succ_add,repeatBlock,repeatBlock,ih,List.append_assoc]

theorem field_more (m n : Nat) : field (m+n)=field m++field n := by
  have join (a b : Nat) : Shield.guard (a+b)=Shield.guard a++Shield.guard b := by
    induction a with
    | zero => rw [Nat.zero_add];rfl
    | succ a ih => rw [Nat.succ_add,Shield.guard,Shield.guard,ih];rfl
  rw [field,Nat.mul_add,join]
  rfl

theorem turn_cost (d : Bool) (g : Nat) :
    space (turn g)=12354*length g ∧ time d (turn g)=duration d*length g ∧
    value d (turn g)=(!d) := by
  obtain ⟨a,_,b,t,_⟩ := Wander.algebra d (line (90*g)) tip
  obtain ⟨p,q,y⟩ := line_cost d (90*g)
  rw [turn,a,t,b,p,q,y,show space tip=12354 by rfl,
    show time d tip=duration d by cases d <;> rfl,length]
  exact ⟨by omega,by rw [Nat.mul_succ],by cases d <;> rfl⟩

theorem ramp_cost (d : Bool) (g : Nat) :
    space (ramp g)=4983+12354*length g ∧ time d (ramp g)=3742+9294*length g ∧
    value d (ramp g)=true := by
  obtain ⟨a,_,b,t,_⟩ := Wander.algebra d clear (turn g)
  obtain ⟨p,q,y⟩ := turn_cost false g
  rw [ramp,a,t,b,show value d clear=false by rfl,p,q,y]
  exact ⟨rfl,rfl,rfl⟩

theorem end_cost (d : Bool) (g k : Nat) :
    space (endRail g k)=11940*k+12354*length g ∧
    time d (endRail g k)=8880*k+duration d*length g ∧ value d (endRail g k)=d := by
  obtain ⟨a,_,b,t,_⟩ := Wander.algebra d (field k) (line (length g))
  obtain ⟨p,q,y⟩ := count_size d k
  obtain ⟨u,v,r⟩ := line_cost d (length g)
  rw [endRail,a,t,b,p,q,y,u,v,r]
  exact ⟨rfl,rfl,rfl⟩

theorem costs (d : Bool) (g : Nat) :
    space (gate g)=width g ∧ time d (gate g)=ticks g ∧ value d (gate g)=true := by
  obtain ⟨a,_,b,t,_⟩ := Wander.algebra d (ramp g) (endRail g g)
  obtain ⟨p,q,y⟩ := ramp_cost d g
  obtain ⟨u,v,r⟩ := end_cost true g g
  rw [gate,a,t,b,p,q,y,u,v,r,show duration true=9226 by rfl,width,ticks]
  exact ⟨by omega,by omega,rfl⟩

def sign (z : Int) := decide (z≤0)
def high (g : Nat) (z : Int) := ramp g++field (-z).toNat
def low (g : Nat) (z : Int) := clear++line (length g-z.toNat)
def front (g : Nat) (z : Int) := if sign z then high g z else low g z
def finalPart (g : Nat) (z : Int) :=
  if sign z then endRail g (g-(-z).toNat) else (line (z.toNat-1)++tip)++endRail g g

theorem divide (g : Nat) (z : Int) (h : - (↑g:Int)≤z) (l : z≤↑g) :
    gate g=front g z++finalPart g z := by
  unfold front finalPart
  by_cases e : z≤0
  · rw [if_pos (by simp [sign,e]),if_pos (by simp [sign,e]),gate,high,endRail,endRail,
      show field g=field (-z).toNat++field (g-(-z).toNat) by
        rw [←field_more,show (-z).toNat+(g-(-z).toNat)=g by omega]]
    simp only [List.append_assoc]
  rw [if_neg (by simp [sign,e]),if_neg (by simp [sign,e]),gate,ramp,turn,low,
    show line (90*g)=line (length g-z.toNat)++line (z.toNat-1) by
      rw [←line_more,show length g-z.toNat+(z.toNat-1)=90*g by unfold length;omega]]
  simp only [List.append_assoc]

theorem starts (g : Nat) (z : Int) : ∃q,finalPart g z=.bare::q := by
  have h (k : Nat) : ∃q,endRail g k=.bare::q := by
    cases k with
    | zero => exact ⟨_,rfl⟩
    | succ k => rw [endRail,field,show 5*k.succ=5*k+4+1 by omega,Shield.guard];exact ⟨_,rfl⟩
  unfold finalPart
  split
  · exact h _
  cases z.toNat-1 with
  | zero => exact ⟨_,rfl⟩
  | succ m => exact ⟨_,rfl⟩

end Rule30.LampStop.Octave.Meter.Gate
