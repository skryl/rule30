import Rule30.WatchHeadCanalSoloArmedRecords

/-! A single generated low chooses launch at the nineteenth
opportunity. Changing just that cell sends the quiet branch instead. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000

open Plan.Packed (join)

variable {x : Row} {j : Int} {n w k : Nat}

theorem finish (h : Prefix x j n w) (g : valid 32 closed n w k=true) (l : 11≤j) :
    Quiet x j := by
  intro t
  by_cases e : t<11*k
  · exact h.early g l e
  have v := (recorded h g).1
  have z : Present (run x (11*k)) (j+↑k) true := ⟨v.west,v.packet⟩
  have f := Gate.quiet _ _ (by omega : 11≤j+↑k) z (t-11*k)
  rw [←run_add,show 11*k+(t-11*k)=t by omega] at f
  rw [f]
  unfold beatAt Steer.wall Steer.base;congr 2;omega

def override (x : Row) (j : Int) (b : Bool) : Row :=
  fun i => if i=j+33 then b else x i

theorem point (h : Prefix x j 39 contact) : x (j+33)=false := by
  have z := h.packet 33 (by decide)
  rw [show (↑(33:Nat):Int)=33 by decide] at z
  rw [←z];decide

theorem send (h : Prefix x j 39 contact) :
    Prefix (run x 11) (j+1) 32 F :=
  h.forced (by decide +kernel)

theorem edited (h : Prefix x j 39 contact) :
    Prefix (override x j true) j 39 (join 1 32 B 30) := by
  refine ⟨?_,?_⟩
  · intro i l;rw [override,if_neg (by omega),h.west i l]
  intro i l
  have z : ∀u : Fin 39,(join 1 32 B 30).testBit u.val=
      if u.val=33 then true else contact.testBit u.val := by decide +kernel
  have f : (join 1 32 B 30).testBit i=if i=33 then true else contact.testBit i := z ⟨i,l⟩
  rw [f,override,h.packet i l]
  by_cases q : i=33
  · rw [if_pos q,if_pos (by omega)]
  rw [if_neg q,if_neg (by omega)]

theorem veto (h : Prefix x j 39 contact) (l : 11≤j) :
    Quiet (override x j true) j := by
  have p := (edited h).forced (show Check 39 (join 1 32 B 30) 32 [closed] by decide +kernel)
  intro t
  by_cases e : t<11
  · exact (edited h).shield t 0 (by omega)
  have z : Present (run (override x j true) 11) (j+1) true := ⟨p.west,p.packet⟩
  have f := Gate.quiet _ _ (by omega : 11≤j+1) z (t-11)
  rw [←run_add,show 11+(t-11)=t by omega] at f
  rw [f]
  unfold beatAt Steer.wall Steer.base;congr 2;omega

def changed (x : Row) (j : Int) (t : Nat) :=
  if t<198 then run x t else run (override (run x 198) (j+18) true) (t-198)

theorem prevented (h : Prefix x j 284 seed) (l : 11≤j) (t : Nat) :
    changed x j t 0=beatAt j t 0 := by
  rw [changed];split
  · exact h.early lastLive l (by omega)
  have a : Prefix (run x 198) (j+18) 39 contact := (recorded h lastLive).1
  rw [veto a (by omega)]
  unfold beatAt Steer.wall Steer.base;congr 2;omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed
