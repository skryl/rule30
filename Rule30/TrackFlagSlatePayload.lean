import Rule30.TrackFlagSlateReport

/-! One tick after the Duo terminator, the western sensor reads
the selected bit. A pause reads one and a unit advance reads zero.
These are literal cells of the same Rule 30 orbit. -/
namespace Rule30.TrackFlag.Walk.Feed
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {p : CTS.Program} {e : Nat} {w : Word}

theorem westLow (g : valid p e) (h : wins w e) :
    frame ((Queue.code p).row w) (finish p e+1) (ray e-3)=false := by
  have m := emptyWide g h
  let x := (Queue.code p).row w
  let f := finish p e
  have a : ∀i,ray e-3≤i → i<ray e → frame x f i=false := by
    intro i l v
    exact before (fun j k u => m j (by omega) (by unfold ray depth at v;omega))
  rw [update,a _ (by omega) (by omega),a _ (by omega) (by omega),a _ (by omega) (by omega)]
  rfl

theorem payload (g : valid p e) (h : wins w e) :
    (view p ((Queue.code p).row w) (finish p e+2)).1=Slate.signal e := by
  have y := westLow g h
  have c := (arrived g h).2.2
  rw [atRay (endAt g),Duo.peak,Prod.mk.injEq] at c
  rw [atRay (secondAt g)]
  cases z : Slate.signal e
  · simp only [Bool.false_eq_true,if_false]
    rw [update,c.1,c.2]
    rfl
  simp only [if_true]
  rw [update,y,show ray e-3+1=ray e-2 by omega,c.1]
  rfl

end Rule30.TrackFlag.Walk.Feed
