import Rule30.WatchHeadCanalWireCommands
import Rule30.WatchHeadCanalWireTwice
import Rule30.WatchHeadCanalWireStop
import Rule30.WatchHeadCanalWireRaw

/-! Diagnostics use single-cell changes to the physical row at
the stated dates. Edited rows need not be valid Queue encodings. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
open Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)

variable (n : Nat) (p a b : Bool)

theorem link (r t j : Nat) (h : (sender n p a b).tap r=root n+↑j) :
    Fork.cut (sender n p a b) r t=edit n p a b t j := by
  rw [Fork.cut,h,actual,edit]

theorem altered (t j u k : Nat) :
    run (edit n p a b t j) u (root n+↑k+↑(t+u:Nat)) =
      (Ray.walk (Ray.walk (bits p a b) t ^^^ 2^j) u).testBit k := by
  have h := Fork.switch (Fork.advance (upper n p a b) t) j
  rw [show root n+↑t+↑j=root n+↑j+↑t by omega] at h
  have q := Fork.advance h u k
  rw [show root n+↑t+↑u+↑k=root n+↑k+↑(t+u:Nat) by omega] at q
  exact q

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem rawLevel :
    let t := 8*last true b
    run (edit n p true b 7 37) (t-7) (root n+↑(child b)+↑t)=(!p) := by
  intro t
  have e := altered n p true b 7 37 (t-7) (child b)
  have h : 7≤t := by unfold t;cases b <;> decide
  rw [show 7+(t-7)=t by omega] at e
  rw [e]
  unfold t
  cases p <;> cases b <;> decide +kernel

theorem birthLevel :
    let t := 8*last true b
    run (edit n true true b 3080 (child b)) (t-3080) (root n+↑(child b)+↑t)=false := by
  intro t
  have e := altered n true true b 3080 (child b) (t-3080) (child b)
  have h : 3080≤t := by unfold t;cases b <;> decide
  rw [show 3080+(t-3080)=t by omega] at e
  rw [e]
  unfold t
  cases b <;> decide +kernel

theorem rawControl :
    let t := 8*last true b
    let y := edit n p true b 7 37
    run (place n p true b) 7 (root n+↑(37:Nat)+↑(7:Nat))=p ∧
    y (root n+↑(37:Nat)+↑(7:Nat))=(!p) ∧
    run y (t-7) (root n+↑(child b)+↑t)=(!p) ∧
    (if p then ¬Watched.alarm.eventually y
      else Watched.Control.First y (stamp n b-7)) := by
  have h := (literals n p true b).2.2.2.2.2
  rw [actual] at h
  refine ⟨h,?_,rawLevel n p b,?_⟩
  · simp [edit,flip,trial];exact h
  cases p <;> cases b
  · rw [show stamp n false-7=1912031+129*n by simp [stamp];omega]
    exact setLate n
  · rw [show stamp n true-7=1912018+129*n by simp [stamp];omega]
    exact setEarly n
  · exact clearLate n
  exact clearEarly n

theorem veto :
    let c := sender n true true b
    let t := 8*last true b
    c.Mark 3 2 (c.row (last true b)) ∧
    c.row (last true b) (c.tap 7)=true ∧
    ¬c.Mark 3 2 (Fork.viewed c 7 t 0) ∧
    ¬Watched.alarm.eventually (Fork.cut c 7 t) ∧
    ¬Watched.alarm.eventually (Fork.cut c 7 3080) := by
  intro c t
  have e := (finalMove n true b).2.2.2.2
  refine ⟨(arrivalMark n true true b).mpr ⟨rfl,rfl⟩,generated n true b,
    Fork.noMark e (Fork.contrast (m:=last true b) (t:=t) (d:=0) (by unfold t;rw [rate];omega)) _ _,?_⟩
  unfold c t
  rw [link n _ _ _ _ _ _ (finalTap n true b),link n _ _ _ _ _ _ (finalTap n true b)]
  cases b
  · exact ⟨vetoLate n,blockLate n⟩
  exact ⟨vetoEarly n,blockEarly n⟩

theorem retimed :
    let c := sender n true true b
    let d := sender n true true (!b)
    let y := Fork.cut c 4 3080
    let u := 8*second (!b)
    let j := d.tap 7+↑(3080+u:Nat)
    c.row 385 (c.tap 4)=b ∧
    y (c.tap 4+↑(3080:Nat))=(!b) ∧
    Watched.Control.First y (stamp n (!b)-3080) ∧
    ¬Watched.alarm.eventually (flip (run y u) j) := by
  intro c d y u j
  have h : c.row 385 (c.tap 4)=b := (reads n true true b).2
  have g : run c.x 3080 (c.tap 4+↑(3080:Nat))=b := h
  refine ⟨h,(Fork.flipValue c 4 3080).trans (by rw [g]),?_⟩
  unfold y c j d u
  rw [link n _ _ _ _ _ _ (literals n true true b).2.1,finalTap]
  cases b
  · rw [show stamp n (!false)-3080=1908945+129*n by simp [stamp];omega]
    exact ⟨shiftEarly n,fromLate n⟩
  rw [show stamp n (!true)-3080=1908958+129*n by simp [stamp];omega]
  exact ⟨shiftLate n,fromEarly n⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Wire
