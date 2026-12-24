import Rule30.QueueDialKiteClock

/-! The observer requests no named tap, rank, word length or width.
Each front or rear reflector is a physical separation in the
external signal model. The cyclic table supplies the appendants. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
open Pulse (Word)
open Ruler (frame)
local notation "line" => Beacon.code.row
set_option Elab.async false
set_option maxRecDepth 4800
set_option maxHeartbeats 650000

open Beacon (Wall)
local notation "flow" => HiddenTile.Ivy.Fifo.line

def head : Option Nat → Option Bool
  | some 0 => some false
  | some 1 => some true
  | _ => none

def path (p : CTS.Program) (x : Row) (d : Nat) : Nat → Nat → Wall → Wall → Prop
  | 0,t,a,q => t=4 ∧ a=⟨1,d+1⟩ ∧ launch d q
  | n+1,t,a,q =>
    ∃s f r b u k,path p x d n s f r ∧ head (packet x d s)=some b ∧
      pop f (d+s) b u a ∧ Beacon.write r (d+s+u) (production p (3*n) b) k q ∧ t=s+(u+k)

theorem front (p : CTS.Program) (x : Row) (d n t : Nat) (a q : Wall)
    (g : path p x d n t a q) :
    a.active (d+t) ∧ a.dist=2^(3*n) := by
  induction n generalizing t a q with
  | zero =>
    obtain ⟨rfl,rfl,_⟩ := g
    exact ⟨by simp only [Wall.active];omega,rfl⟩
  | succ n ih =>
    obtain ⟨s,f,r,b,u,k,z,_,h,_,rfl⟩ := g
    obtain ⟨l,e⟩ := ih s f r z
    obtain ⟨_,rfl⟩ := (popped _ _ _ _ _ l).mp h
    refine ⟨by simp only [Wall.active];omega,?_⟩
    rw [Nat.mul_succ 3 n,Nat.pow_add _ _ 3,←e]

variable (p : CTS.Program) (w : Word)

theorem choice (n t : Nat) (q : Wall) (g : Beacon.path p (line w) (Beacon.delay w) n t q) :
    let z := packet (line w) (Beacon.delay w) t
    let y := Beacon.sample (line w) (Beacon.delay w) t (3*n)
    head z=y ∧ (z=some 2 ↔ y=none) := by
  obtain ⟨r,h⟩ := (Beacon.reached p w n t).mp ⟨q,g⟩
  have v := (Pin.sound p w n t r h).2
  dsimp only
  rw [Beacon.read,Pin.input p w v]
  have f := v.1
  have z := elapsed p w n t r h
  generalize flow p w n=y at f ⊢
  cases y with
  | nil => rw [decode w n t _ z f];simp [head]
  | cons b x => cases b <;> rw [decode w n t _ z f] <;> simp [head]

theorem route (n t : Nat) (q : Wall) :
    (∃a,path p (line w) (Beacon.delay w) n t a q) ↔
      Beacon.path p (line w) (Beacon.delay w) n t q := by
  induction n generalizing t q with
  | zero =>
    constructor
    · rintro ⟨_,h,_,g⟩
      exact ⟨h,(caught ..).mp g⟩
    rintro ⟨h,g⟩
    exact ⟨_,h,rfl,(caught ..).mpr g⟩
  | succ n ih =>
    constructor
    · rintro ⟨a,s,f,r,b,u,k,y,z,v,l,e⟩
      have h := (ih s r).mp ⟨f,y⟩
      obtain ⟨ready,c⟩ := front _ _ _ _ _ _ _ y
      have j := ((popped _ _ _ _ _ ready).mp v).1
      rw [c] at j
      exact ⟨s,r,b,u+k,h,(choice p w _ _ _ h).1.symm.trans z,⟨u,k,j,l,rfl⟩,e⟩
    rintro ⟨s,r,b,a,h,z,⟨u,k,j,l,rfl⟩,e⟩
    obtain ⟨f,y⟩ := (ih s r).mpr h
    obtain ⟨ready,c⟩ := front _ _ _ _ _ _ _ y
    rw [←c] at j
    exact ⟨_,s,f,r,b,u,k,y,(choice p w _ _ _ h).1.trans z,
      (popped _ _ _ _ _ ready).mpr ⟨j,rfl⟩,l,e⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
