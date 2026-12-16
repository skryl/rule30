import Rule30.CouplerWicketListen

namespace Rule30.TrackFront
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
set_option maxRecDepth 8192
set_option Elab.async false

/-! Two short words suffice for a permanent veto at phase 124.
Nothing about the other cells to the east is required. -/

open Mill (slide slideRun)
open Center.Reverse (word short)
open Packet (Has)

def Seal (x : Row) (a : Int) :=
  Base x a 124 ∧ (word x a 4=8 ∨ word x a 6=0)

variable {x : Row} {a i : Int}

set_option maxHeartbeats 1400000 in
theorem Seal.lock (h : Seal x a) : Cut.Locked (slide x (a-8)) 10 := by
  constructor
  · intro i l
    rw [slide,h.1 _ (by omega)]
    exact same (by omega)
  let v : Fin 128 := ⟨word x a 7,short ..⟩
  have z : Has (slide x (a-8)) 6 9 (3+4*v.val) := by
    have c : ∀ w : Fin 128,∀ j : Fin 9,(3+4*w.val).testBit j.val=
        if j.val<2 then bit (122+↑j.val) else w.val.testBit (j.val-2) := by decide +kernel
    intro i l
    rw [c v ⟨i,l⟩,slide]
    dsimp only [v]
    split
    · rw [h.1 _ (by omega),show 124+(6+↑i+(a-8)-a)=122+↑i by omega]
    rw [Center.word_bit _ _ (by omega)]
    congr 1;omega
  rw [Cut.chip z (r:=0) (by decide) (by decide)]
  have r : ∀ w : Fin 128,w.val%2^4=8 ∨ w.val%2^6=0 →
      (shield 10).testBit (((3+4*w.val) >>> 0)%2^9)=true := by decide +kernel
  apply r v
  dsimp only [v]
  rw [Port.shrink _ _ _ _ (by decide),Port.shrink _ _ _ _ (by decide)]
  exact h.2

theorem Seal.background (h : Seal x a) (e : i<a-2) (t : Nat) :
    run x t i=bit (124+39*↑t+(i-a)) := by
  have u := (h.lock.keep (by decide) t).1 (i-(a-8)) (by omega)
  rw [slideRun,slide,Int.sub_add_cancel] at u
  exact u.trans (same (by omega))

theorem Seal.silent (h : Seal x a) (e : i<a-2) : ¬Reports x i := by
  rintro ⟨t,v⟩
  apply v
  rw [h.background e,h.background e]
  exact same (by omega)

end Rule30.TrackFront
