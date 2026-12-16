import Rule30.CouplerFlareBoard

/-! An autonomous four-bit message to a fixed site. After initialization
the receiver only observes site two. The sampling schedule uses the first
local 00 as its origin. -/
namespace Rule30.Coupler.FlareMark
open Rotor.Front.Pair.Compass
open Queue
open Queue.Fast (Clock Top)
open Queue.Tower.Sentry.Canal.Refrain (program current marked mark agrees active)
open Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Pulse (Word)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option Elab.async false


variable (f : Fault)

theorem fromWrite (t : Nat) : run (trial 0 f) t=branch 0 f (170+t) := by
  rw [branch,if_neg (by omega),Nat.add_sub_cancel_left]

theorem pairAt (t : Nat) :
    doubles (run (trial 0 f)) t ↔ doubles (branch 0 f) (170+t) := by
  rw [doubles,doubles,fromWrite,fromWrite,Nat.add_assoc]

theorem firstAt (t : Nat) :
    detectsFirst (run (trial 0 f)) t ↔ detectsFirst (branch 0 f) (170+t) := by
  have v : detectsFirst (branch 0 f) (date f+29) := (trigger f _).mpr rfl
  constructor
  · intro h
    refine ⟨(pairAt f t).mp h.1,?_⟩
    intro i hi p
    by_cases q : i<170
    · exact v.2 i (by unfold date;omega) p
    apply h.2 (i-170) (by omega)
    rw [pairAt,Nat.add_sub_of_le (by omega)]
    exact p
  intro h
  exact ⟨(pairAt f t).mpr h.1,fun i l p => h.2 _ (by omega) ((pairAt f i).mp p)⟩

theorem confirmAt (t : Nat) :
    confirms (run (trial 0 f)) t ↔ confirms (branch 0 f) (170+t) := by
  rw [confirms,confirms,fromWrite,fromWrite,Nat.add_assoc,Nat.add_assoc]

theorem decodeAt (t : Nat) :
    decode (run (trial 0 f)) t=decode (branch 0 f) (170+t) := by
  rw [decode,decode,fromWrite,fromWrite,fromWrite,fromWrite]
  simp only [Nat.add_assoc]

theorem manual (w : Word) : receives (run (trial 0 f)) w ↔ pattern f=w := by
  constructor
  · rintro ⟨t,h,v⟩
    rw [firstAt,trigger] at h
    rwa [decodeAt,h,readBack] at v
  intro h
  have p : 170+(date f-141)=date f+29 := by unfold date;omega
  exact ⟨date f-141,by rw [firstAt,trigger,p],by rw [decodeAt,p,readBack,h]⟩

theorem acceptsAt : accepts (run (trial 0 f)) ↔ pattern f=Siren.flag := by
  rw [←replaced 0,←selective]
  constructor
  · rintro ⟨t,h,v⟩
    exact ⟨_,(firstAt f t).mp h,(confirmAt f t).mp v⟩
  rintro ⟨t,h,v⟩
  have l : 170≤t := by rw [(trigger f t).mp h];unfold date;omega
  exact ⟨t-170,by rw [firstAt,Nat.add_sub_of_le l];exact h,
    by rw [confirmAt,Nat.add_sub_of_le l];exact v⟩

theorem channel (a b c d : Bool) (w : Word) :
    receives (run (transmitter.row [a,b,c,d])) w ↔ [a,b,c,d]=w := by
  rw [transmit,manual,format]

theorem recognizes (a b c d : Bool) :
    accepts (run (transmitter.row [a,b,c,d])) ↔ [a,b,c,d]=Siren.flag := by
  rw [transmit,acceptsAt,format]

end Rule30.Coupler.FlareMark
