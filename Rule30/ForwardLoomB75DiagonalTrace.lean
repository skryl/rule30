import Rule30.ForwardLoomB75DiagonalWatch

namespace Rule30.ForwardLoom.B75.Diagonal
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Rule30.Ruler (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has agree evolve)
open Rule30.Plan.Packed (join)
set_option Elab.async false
set_option maxHeartbeats 2000000

/-! Relate the faster clock to the verified three-high criterion.
The 18-fold padding below occurs only in the proof. Multiplying physical
pulse dates by 36 preserves every residue modulo 35. -/

open Rule30.TrackChime
open Rule30.TrackChime.Beat (kind)
open Rule30.TrackChime.Trio (State latch)

def trace (u : Nat → Bool) (d t : Nat) := ∃n,u n=true ∧ date d n=t
def spread (u : Nat → Bool) (n : Nat) := if n%18=0 then u (n/18) else false
def scale (d t : Nat) := d+36*(t-d)

theorem transfer (u : Nat → Bool) (d : Nat) :
    Beat.Routed (trace u d) (Trio.trace (spread u) d) (scale d) := by
  constructor
  · rintro a b ⟨i,_,rfl⟩ ⟨j,_,rfl⟩ g
    unfold scale date at *
    omega
  · rintro t ⟨i,_,rfl⟩
    unfold scale date
    omega
  intro t
  constructor
  · rintro ⟨n,p,rfl⟩
    rw [spread] at p
    split at p
    · refine ⟨date d (n/18),⟨_,p,rfl⟩,?_⟩
      unfold scale date Trio.date
      omega
    contradiction
  rintro ⟨t,⟨n,p,rfl⟩,rfl⟩
  refine ⟨18*n,?_,?_⟩
  · rw [spread,if_pos (by omega),show 18*n/18=n by omega,p]
  unfold scale date Trio.date
  omega

theorem atTick (d n : Nat) : kind (Trio.date d (18*n))=mode d n := by
  unfold mode kind Trio.date date
  rw [show (d+2097152*(18*n))%35=(d+1048576*n)%35 by omega]

theorem stage (u : Nat → Bool) (d n k : Nat) (g : k<18) :
    Trio.scan (spread u) d (18*n+1+k)=Trio.scan (spread u) d (18*n+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [←Nat.add_assoc,Trio.scan,spread,if_neg (by omega),ih (by omega)]
    rfl

theorem compare (u : Nat → Bool) (d n : Nat) :
    Trio.scan (spread u) d (18*n)=scan standard u d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 18*(n+1)=18*n+1+17 by omega,stage _ _ _ _ (by decide),Trio.scan,
      atTick,ih,spread,if_pos (by omega),show 18*n/18=n by omega,scan]
    rfl

theorem recognized (u : Nat → Bool) (d : Nat) :
    (∃n,scan standard u d n=3) ↔ Trio.locked (trace u d) := by
  rw [←Trio.transport (transfer u d),←Trio.recognized]
  constructor
  · rintro ⟨n,p⟩
    exact ⟨18*n,(compare u d n).trans p⟩
  rintro ⟨m,p⟩
  have eq : Trio.scan (spread u) d (18*(m/18+1))=3 := by
    by_cases l : m%18=0
    · rw [show 18*(m/18+1)=18*(m/18)+1+17 by omega,stage _ _ _ _ (by decide),
        Trio.scan,show 18*(m/18)=m by omega,p]
      exact (by decide +kernel : ∀h : Beat.Kind,∀b,latch h 3 b=3) _ _
    have s := stage u d (m/18) (m%18-1) (by omega)
    rw [show 18*(m/18)+1+(m%18-1)=m by omega,p] at s
    rw [show 18*(m/18+1)=18*(m/18)+1+17 by omega,stage _ _ _ _ (by decide),←s]
  exact ⟨_,(compare u d _).symm.trans eq⟩

end Rule30.ForwardLoom.B75.Diagonal
