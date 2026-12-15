import Rule30.TwoFiveMuxCausal

/-!
Physical coordinates, including the detector placement. At every
low-to-high transition the preceding write or its complement is a
one-cell causal control of the later positive alarm.
-/
namespace Rule30.Two.Feedback.Five.Mux
open Recurrent
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Rhythm

def offset (n : Nat) (d : Device) : Int :=
  let m := Receiver.rounds (dateIn n)
  6*↑(Handoff.span m d+Handoff.delay m d)

def port (n : Nat) (d : Device) := offset n d+base n

def patch (k : Nat) (d : Device) (r : Row) :=
  toggle (run (board (k+1) d r) (tick r k)) (port (k+1) d+4-phase r k)

theorem placement (n : Nat) (d : Device) (r : Row) (i : Int) :
    board n d r i=core n d r (i-port n d) := by
  change core n d r (i-offset n d-base n)=_
  rw [port,show i-(offset n d+base n)=i-offset n d-base n by omega]

theorem present (n : Nat) (d : Device) (r : Row) (i : Int) (hi : 0≤i) :
    board n d r (port n d+i)=r i := by
  rw [placement,show port n d+i-port n d=i by omega]
  exact (pre n d r).2 i hi

theorem measured {k n : Nat} (d : Device) (r : Row) (h : k≤n) :
    run (board n d r) (11*k+4) (port n d)=(!output r k) ∧
    run (board n d r) (11*k+5) (port n d-1)=output r k ∧
    run (board n d r) (11*k+6) (port n d-2)=(!output r k) := by
  have e : board n d r=fun i => seed n d r (i-offset n d) := rfl
  rw [e,translate,translate,translate,port,
    show offset n d+base n-offset n d=base n by omega,
    show offset n d+base n-1-offset n d=base n-1 by omega,
    show offset n d+base n-2-offset n d=base n-2 by omega]
  exact saved d r h

theorem place_patch (k : Nat) (d : Device) (r : Row) :
    patch k d r=Receiver.board (dateIn (k+1)) d (altered k d r) := by
  have e : board (k+1) d r=fun i => seed (k+1) d r (i-offset (k+1) d) := rfl
  funext i
  change toggle _ _ _=altered k d r (i-offset (k+1) d)
  rw [e,toggle,translate,altered,toggle,atSite,port]
  split
  · rw [if_pos (by omega)]
  rw [if_neg (by omega)]

theorem contrast {r : Row} {k : Nat} (off : output r k=false) (on : output r (k+1)=true) :
    let d := Device.skip
    let y := board (k+1) d r
    let j := port (k+1) d
    let z := patch k d r
    (∀ i, z i≠run y (tick r k) i ↔ i=j+4-phase r k) ∧
    run y (11*k+5) (j-1)=false ∧ run z (11*k+5-tick r k) (j-1)=true ∧
    (∀ t, detector.fires (run y t) ↔ t=Receiver.date (dateIn (k+1)) d) ∧
    ∀ t, ¬detector.fires (run z t) := by
  refine ⟨fun _ => toggle_one ..,(measured _ _ (Nat.le_succ k)).2.1.trans off,?_,?_,?_⟩
  · rw [place_patch]
    change run (fun i => altered k Device.skip r (i-offset (k+1) Device.skip)) _ _=true
    rw [translate,port,show offset (k+1) Device.skip+base (k+1)-1-offset (k+1) Device.skip=
      base (k+1)-1 by omega]
    exact (incoming _ off).1
  · intro t
    rw [alarm,on]
    exact and_iff_left rfl
  intro t
  rw [place_patch,changed _ off]
  exact fun h => (by decide : Device.skip.action 4≠0) h.2

theorem opportunities (r : Row) (n : Nat) :
    ∃ k, n≤k ∧ k≤n+7 ∧ output r k=false ∧ output r (k+1)=true :=
  (mount.ready r (-9)).rise n

end Rule30.Two.Feedback.Five.Mux
