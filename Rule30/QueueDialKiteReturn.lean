import Rule30.QueueDialKiteTransit

/-! A single eastbound message lane suffices. There is at most one
return in flight at any site and tick, even when the packet is blank. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
open Pulse (Word)
open Ruler (frame)
local notation "line" => Beacon.code.row
set_option Elab.async false
set_option maxRecDepth 4800
set_option maxHeartbeats 650000

variable (x : Row)

def last (u : Nat) : Bool :=
  match u with
  | 0 => false
  | t+1 => last t || run x t 0

theorem triggered (d : Nat) :
    (run x d 0 && !last x d)=true ↔ Beacon.trigger x d := by
  have h : last x d=false ↔ ∀u<d,run x u 0=false := by
    induction d with
    | zero => simp [last]
    | succ d ih =>
      rw [last,Bool.or_eq_false_iff,ih]
      constructor
      · rintro ⟨f,g⟩ u l
        by_cases q : u=d
        · subst u;exact g
        exact f u (by omega)
      exact fun f => ⟨fun u l => f u (by omega), f d (by omega)⟩
  rw [Bool.and_eq_true,(show ∀b : Bool,(!b)=true ↔ b=false by decide),h]
  rfl

variable (d : Nat)

def send (u z : Nat) :=
  if d≤u ∧ (u-d)%4=0 ∧ z=scout (u-d) then some (lane x u z) else none

def east : Nat → Nat → Option (Option Nat)
  | 0,z => send x d 0 z
  | u+1,z =>
    match send x d (u+1) z with
    | some y => some y
    | none => east u (z+1)

def flight (u z : Nat) (y : Option Nat) :=
  ∃t k,u=d+4*t+k ∧ scout (4*t)=z+k ∧ packet x d t=y

theorem sent (u z : Nat) (y : Option Nat) :
    send x d u z=some y ↔ ∃t,u=d+4*t ∧ z=scout (4*t) ∧ packet x d t=y := by
  rw [send]
  constructor
  · split
    · next g =>
      rintro a
      refine ⟨(u-d)/4,by omega,by rw [show 4*((u-d)/4)=u-d by omega];exact g.2.2,?_⟩
      rw [packet,show d+4*((u-d)/4)=u by omega,show 4*((u-d)/4)=u-d by omega,←g.2.2]
      exact Option.some.inj a
    intro e;contradiction
  rintro ⟨t,rfl,rfl,rfl⟩
  rw [if_pos (by unfold scout;omega)];rfl

theorem lone (u z : Nat) (y b : Option Nat)
    (a : flight x d u z y) (g : flight x d u z b) : y=b := by
  obtain ⟨i,k,h,j,rfl⟩ := a
  obtain ⟨l,m,r,s,rfl⟩ := g
  unfold scout at j s
  rw [show i=l by omega]

theorem relay (u z : Nat) (y : Option Nat) :
    east x d u z=some y ↔ flight x d u z y := by
  induction u generalizing z with
  | zero =>
    rw [east,sent]
    constructor
    · rintro ⟨t,g,f,a⟩
      exact ⟨t,0,g,f.symm,a⟩
    rintro ⟨t,k,g,f,a⟩
    exact ⟨t,by omega,by omega,a⟩
  | succ u ih =>
    rw [east]
    cases h : send x d (u+1) z with
    | some b =>
      obtain ⟨t,l,g,a⟩ := (sent ..).mp h
      have q : flight x d (u+1) z b := ⟨t,0,l,g.symm,a⟩
      exact ⟨fun r => (Option.some.inj r) ▸ q,fun e => congrArg some (lone _ _ _ _ _ _ q e)⟩
    | none =>
      change east x d u (z+1)=some y ↔ _
      rw [ih]
      constructor
      · rintro ⟨t,k,g,l,a⟩
        exact ⟨t,k+1,by omega,by omega,a⟩
      rintro ⟨t,k,g,l,a⟩
      cases k with
      | zero =>
        have q := (sent x d (u+1) z y).mpr ⟨t,g,l.symm,a⟩
        rw [h] at q;contradiction
      | succ k => exact ⟨t,k,by omega,by omega,a⟩

theorem atOrigin (u : Nat) (y : Option Nat) :
    east x d u 0=some y ↔ delivered x d u y := by
  rw [relay]
  constructor
  · rintro ⟨t,k,g,l,a⟩
    exact ⟨t,by omega,a⟩
  rintro ⟨t,g,a⟩
  exact ⟨t,_,g,by omega,a⟩

theorem table (p : CTS.Program) (n : Nat) (b : Bool) :
    production p (3*n) b=if b then p.rules (Cursor.slot p n) else [] := by
  rw [Cursor.position];rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Kite
