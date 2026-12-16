import Rule30.DoubleRelayBobbinTrackSoloFenceReefDuoFace

/-! Single generated-cell changes. The high length bit is causally necessary even at the subsequent local write port, before any interpretation of the receiver. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Duo
open Packet Reply
variable {x : Row} {d : Int} {q b : Bool} {w v a : Nat}

theorem Held.replace (h : Held x d w) (a : Nat) (r : Bool) (m : v%8=4)
    (e : ∀j : Fin 15,v.testBit j.val=(if j.val=a then r else w.testBit j.val)) :
    Held (store x (d+a) r) d v := by
  apply Held.given _ _ m
  · intro i l
    rw [store,if_neg (by omega),h.front.west _ l]
  intro j l
  rw [e ⟨j,l⟩,store,h.packet j l]
  by_cases p : j=a
  · simp [p]
  rw [if_neg p,if_neg (by omega)]

/-- When the first digit is high, the payload at offset thirteen
can be substituted directly. This is a change to one cell. -/
theorem payload (h : Ready x d true b) (r : Bool) :
    Ready (store x (d+13) r) d true r := by
  apply h.replace 13 r
  · cases r <;> decide
  cases b <;> cases r <;> decide +kernel

private def missing (b : Bool) := if b then 0x2da4 else 0xda4

private def midway (b : Bool) :=
  if b then [0x2fa4,0x6fa4] else [0xfa4]

private theorem erase0 (h : Ready x d true b) :
    Held (store x (d+9) false) d (missing b) := by
  apply h.replace 9 false
  · cases b <;> decide
  cases b <;> decide +kernel

private theorem midway1 : ∀b,
    check 9 0x79 6 15 15 3 [missing b] (midway b)=true := by decide +kernel

private theorem midway2 : ∀b,
    check 9 0x79 6 15 15 3 (midway b) [state false b]=true := by decide +kernel

/-- Removing the generated length bit actually clears the payload
port twelve ticks later. Even with an arbitrary eastern field, the
code is now the short code at every future checkpoint. -/
theorem shorten (h : Ready x d true b) :
    Ready (run (store x (d+9) false) 12) (d-6) false b := by
  have a := erase0 h
  have g := a.toSlot.pass a.west (by decide) (midway1 b)
  rw [show d-↑(9:Nat)+↑(6:Nat)=d-3 by omega] at g
  have w : Has (run (store x (d+9) false) 6) (d-3-9) 9 0x79 := by
    intro i l
    rw [a.front.move.west _ (by omega),show d-3-9+↑i-(d-3)=(i:Int)-9 by omega]
    exact (show ∀j : Fin 9,(0x79:Nat).testBit j.val=stock (↑j.val-9)
      by decide +kernel) ⟨i,l⟩
  obtain ⟨z,u,p⟩ := g.pass w (by decide) (midway2 b)
  have f := a.front.move.move
  rw [←run_add,show d-3-3=d-6 by omega] at f
  rw [←run_add,show d-3-↑(9:Nat)+↑(6:Nat)=d-6 by omega,
      show z=state false b by simpa using u] at p
  exact ⟨f,p⟩

theorem suppressed (h : Ready x d true b) :
    run (store x (d+9) false) 12 (d+7)=false := by
  rw [show d+7=d-6+13 by omega]
  exact (register (shorten h)).2.1

end Duo

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
