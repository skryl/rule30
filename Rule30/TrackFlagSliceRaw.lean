import Rule30.TrackFlagSliceRange

/-! The ordinary Solo reader, initialized cold on the last
consecutive samples, gives exactly the retimed answer. It sees
no window annotations, clock bits or internal epoch boundaries. -/
namespace Rule30.TrackPairRead.Slice
open Rotor.Front.Pair.Compass
open Pulse (Word)
open TrackFlag.Glide (P)
open TrackFlag.Slate (matchAt alarm ready confirmed alive)
open TrackFlag.Slate.Registers (image)
open TrackFlag.Slate.Shift (strobe)
open Cluster (group logs)
open Solo (Stamp)
open Fresh (fromTick)
set_option Elab.async false
set_option maxHeartbeats 1800000

def readAt (p : CTS.Program) (m : Nat) (f : Nat → Bool) (t : Nat) :=
  let r := beginAt m t
  if r≤t then Solo.hit p (fromTick f r) (t-r) else false

variable {p : CTS.Program} {m e : Nat} {w : Word}

theorem empty (a : Stamp p) (w : Word) (m e : Nat) :
    let r := beginAt m (last p m e)
    let k := group e
    buffer p w m r k=ready (buffer p w m r k).core := by
  let k := group e
  let r := beginAt m (last p m e)
  have b : r+4≤first p m k := future p m (Nat.le_refl _)
  have l : r≤last p m k := by have := immediate p m k;omega
  have q := quiet a w m r (Nat.zero_le (last p m k-r)) (by
    intro j d x y
    by_cases h : j<k
    · have z : last p m j<r := past p m d h
      omega
    by_cases y' : k=j
    · rw [←y'] at y;omega
    have z : last p m k<last p m j := increasing p m (Cluster.groupPos _) (by omega)
    omega)
  change buffer p w m r k=ready (buffer p w m r k).core
  rw [buffer,q]
  rfl

theorem aligned (a : Stamp p) (w : Word) (m e : Nat) :
    let r := beginAt m (last p m e)
    series w (group e) (buffer p w m r) (reports p w m r) := by
  intro r j h
  exact slot a w (Nat.lt_of_lt_of_le (Cluster.groupPos e) h) (future p m h)

theorem compared (a : Stamp p) (m : Nat) (g : matchAt (P p) w e) :
    readAt p m (trace p w m) (last p m e)=alarm p (P p) w e := by
  have d := future p m (e:=e) (Cluster.floor (Nat.pos_of_ne_zero (alive g.1)))
  have t := immediate p m e
  dsimp only [readAt]
  rw [if_pos (by omega)]
  exact checked (aligned a w m e) (empty a w m e) g

theorem raw (a : Stamp p) (w : Word) (m t : Nat) :
    readAt p m (trace p w m) t=true ↔ ∃e,t=last p m e ∧ alarm p (P p) w e=true := by
  constructor
  · intro h
    have s := h
    dsimp only [readAt] at s
    split at s
    · rename_i l
      obtain ⟨e,_,g,_,d⟩ := requires (r:=beginAt m t) (m:=m) (w:=w) a s
      rw [Nat.add_sub_of_le l] at d
      rw [d,compared a m g] at h
      exact ⟨e,d,h⟩
    exact False.elim (Bool.false_ne_true s)
  rintro ⟨e,rfl,h⟩
  exact (compared a m (confirmed h)).trans h

theorem agrees (a : Stamp p) (w : Word) (m t : Nat) :
    readAt p m (trace p w m) t=Cluster.query p m (trace p w m) t := by
  apply Bool.eq_iff_iff.mpr
  have y := Cluster.atTick a w m t
  dsimp only at y
  rw [raw a,trace,y]
  constructor
  · rintro ⟨e,d,h⟩
    refine ⟨Solo.finish p e+6,?_,(Solo.atTick a w _).mpr ⟨e,rfl,h⟩⟩
    rw [Cluster.liftTime,Solo.appointed,d,last,Nat.add_assoc]
  rintro ⟨j,d,h⟩
  obtain ⟨e,k,u⟩ := (Solo.atTick a w j).mp h
  refine ⟨e,?_,u⟩
  rw [d,k,Cluster.liftTime,Solo.appointed,last,Nat.add_assoc]

end Rule30.TrackPairRead.Slice
