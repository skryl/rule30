import Rule30.WatchHeadLiftPulse

/-!
Ordinary activation by the earlier two-input gate. The known cone
checks through the first two crossings do not assume any pulse shape
before the first certified 52-cell handoff.
-/
namespace Rule30.HeadLift
open Packet Plan.Packed Ruler
open HeadFuse (Pair)

def trigger : Pair := ⟨true,true⟩

def lead :=
  join 1 30 (belt (state 2)) (join 1 30 (belt (state 1)) (patch trigger))

theorem loaded : Has (input trigger) (cut 2) 304 lead := by
  have w := firstBlock trigger
  rw [show cut 0=cut 1+↑(30:Nat) by decide] at w
  have v := (laidBelt trigger 0).append w
  rw [show cut (0+1)=cut 2+↑(30:Nat) by decide] at v
  exact (laidBelt trigger 1).append v

set_option maxHeartbeats 1500000 in
theorem approach : Quiet (input trigger) (cut 2) (state 2) 95 := by
  have q : ∀ s : Fin 95,Wave.fits (state 2+s.val) (evolve lead s.val)=true := by
    decide +kernel
  intro r l
  have h := Quad.Glider.after loaded r (m:=2) (by omega)
  exact (Wave.fitEq h (Nat.le_refl _) rfl).mp (q ⟨r,l⟩)

theorem launch : Wave.Pulse trigger 2 95 0 := by
  have v := intact trigger 2 95 approach
  have u := Quad.Glider.after loaded 95 (m:=114) (by decide)
  rw [show cut 2=cut 3+↑(30:Nat) by decide] at u
  refine ⟨by decide,by decide,by decide +kernel,?_,(v.append u).replace
    (by decide +kernel) (by decide +kernel)⟩
  have g := forward (installed trigger 1) ((quietStep _ 2 _).mpr approach)
  exact fun r l => g r (by omega)

theorem issued (b : Pair) (h : b.high=true) : Wave.Pulse b 2 95 0 := by
  have eq : b=trigger := by cases b;decide +revert +kernel
  rw [eq];exact launch

theorem decision (b : Pair) :
    (b.u && frame (input b) 2 (-15))=b.high := by
  rw [(computed b).1]
  cases b;decide +revert +kernel

end Rule30.HeadLift
