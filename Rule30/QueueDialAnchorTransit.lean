import Rule30.QueueDialAnchorScout

/-! Every bit moves one cell east per tick. A single return lane
suffices. The first-origin shift of three initial spans is only
a proof coordinate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
open Pulse (Word)
open Gong (release)
open Ruler (frame)
open Ripple (Stream Light)
local notation "root" => Beacon.code.row []
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

variable (x : Row) (m : Nat)

def returning : Nat → Nat → Light
  | 0,z => send x m 0 z
  | t+1,z => (send x m (t+1) z).or (returning t (z+1))

def flight (t z y : Nat) :=
  ∃a k,t=2*m+4*a+k ∧ m+2*a=z+k ∧ packet x m a=some y

theorem only (t z y c : Nat) (h : flight x m t z y) (g : flight x m t z c) : y=c := by
  obtain ⟨a,k,l,e,f⟩ := h
  obtain ⟨b,j,r,s,u⟩ := g
  rw [show b=a by omega] at u
  exact Option.some.inj (f.symm.trans u)

theorem moved (t z y : Nat) : returning x m t z=some y ↔ flight x m t z y := by
  induction t generalizing z with
  | zero =>
    rw [returning,sent]
    simp only [crosses]
    constructor
    · rintro ⟨a,⟨g,h⟩,f⟩
      exact ⟨a,0,g,h.symm,f⟩
    rintro ⟨a,k,g,h,f⟩
    exact ⟨a,⟨by omega,by omega⟩,f⟩
  | succ t ih =>
    rw [returning]
    cases h : send x m (t+1) z with
    | some b =>
      obtain ⟨a,l,f⟩ := (sent ..).mp h
      obtain ⟨u,g⟩ := (crosses ..).mp l
      have e : flight x m (t+1) z b := ⟨a,0,u,g.symm,f⟩
      exact ⟨fun r => (Option.some.inj r) ▸ e,
        fun r => congrArg some (only _ _ _ _ _ _ e r)⟩
    | none =>
      change returning x m t (z+1)=some y ↔ _
      rw [ih]
      constructor
      · rintro ⟨a,k,g,l,f⟩
        exact ⟨a,k+1,by omega,by omega,f⟩
      rintro ⟨a,k,g,l,f⟩
      cases k with
      | zero =>
        have e := (sent x m (t+1) z _).mpr ⟨a,(crosses ..).mpr ⟨g,l.symm⟩,f⟩
        rw [h] at e;contradiction
      | succ k => exact ⟨a,k,by omega,by omega,f⟩

theorem arrives (t y : Nat) :
    returning x m t 0=some y ↔ ∃a,t=3*m+6*a ∧ packet x m a=some y := by
  rw [moved]
  constructor
  · rintro ⟨a,k,g,l,f⟩;exact ⟨a,by omega,f⟩
  rintro ⟨a,g,f⟩;exact ⟨a,m+2*a,by omega,by omega,f⟩

def stream (t : Nat) := returning x m (3*m+t) 0

theorem delivered (w : Word) : stream (seed w) (span w)=Sieve.feed := by
  funext t
  have h (y : Nat) : stream (seed w) (span w) t=some y ↔ Sieve.feed t=some y := by
    rw [stream,arrives]
    constructor
    · rintro ⟨a,g,f⟩;rw [contact] at f;rw [show t=6*a by omega];exact f
    intro f
    obtain ⟨a,_,_,_,rfl,_⟩ := (Sieve.messages ..).mp f
    exact ⟨a,rfl,by rw [contact,f]⟩
  cases e : Sieve.feed t with
  | some y => exact (h y).mpr e
  | none =>
    cases l : stream (seed w) (span w) t with
    | none => rfl
    | some y =>
      have := (h y).mp l
      rw [e] at this;contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Anchor
