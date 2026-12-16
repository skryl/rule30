import Rule30.TrackChorusVisit

namespace Rule30.TrackChorus
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)
open HiddenTile.Ivy.Fifo (line config)
open ForwardLoom.Spur (heads)
open TrackClock (gap accepts hit strobes reports)
open TrackStack (Cycle Aligned UnitState Boot tape)

/-- A site at distance d west of zero stores the current pulse
and its five immediately preceding values. -/
abbrev Site := Fin 6 → Bool
abbrev Supply := Nat → Nat → Bool

def update (b : Bool) (west here : Site) : Site :=
  fun i => if i.val=0 then b || west 5 else here ⟨i.val-1,by omega⟩

def relay (x : Supply) : Nat → Nat → Site
  | 0,d => fun i => if i.val=0 then x 0 d else false
  | t+1,d => update (x (t+1) d) (relay x t (d+1)) (relay x t d)

theorem moves (x : Supply) (t d : Nat) (i : Fin 6) :
    relay x t d i=true ↔ ∃s m,x s (d+m)=true ∧ t=s+6*m+i.val := by
  induction t generalizing d i with
  | zero =>
    constructor
    · intro h
      simp only [relay] at h
      split at h
      · exact ⟨0,0,h,by omega⟩
      contradiction
    rintro ⟨s,m,l,r⟩
    have : s=0 := by omega
    have : m=0 := by omega
    subst s m
    simp only [relay];rw [if_pos (by omega)];exact l
  | succ t ih =>
    rw [relay,update]
    split <;> rename_i f
    · rw [Bool.or_eq_true,ih]
      constructor
      · rintro (y|⟨s,m,l,r⟩)
        · exact ⟨t+1,0,y,by omega⟩
        change t=s+6*m+5 at r
        exact ⟨s,m+1,by rw [show d+(m+1)=d+1+m by omega];exact l,by omega⟩
      rintro ⟨s,m,l,r⟩
      cases m with
      | zero => exact .inl (by rw [show t+1=s by omega];exact l)
      | succ m =>
        refine .inr ⟨s,m,?_,?_⟩
        · rw [show d+1+m=d+(m+1) by omega];exact l
        change t=s+6*m+5;omega
    rw [ih]
    constructor <;> rintro ⟨s,m,l,r⟩ <;> exact ⟨s,m,l,by dsimp only at *;omega⟩

theorem zero (x : Supply) (t : Nat) :
    relay x t 0 0=true ↔ ∃s m,x s m=true ∧ t=s+6*m := by
  rw [moves];simp

end Rule30.TrackChorus
