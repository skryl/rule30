import Rule30.DoubleRelayBobbinTrackQuietRelayRun

/-! The two outputs are synchronized in value despite their different
directions and cadences. A single intervention at the decoded head
controls both, on every repetition. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open HiddenTile.Ivy.Fifo (Word line)
open Packet (Has)
set_option Elab.async false

private theorem altered {x y : Row} {i : Int} {k : Nat} {b : Bool}
    (e : Rightmost y x i) (h : Has x i 4 (Clash.code k b)) :
    Has y i 4 (Clash.code k (!b)) := by
  have f : ∀c : Fin 9,c.val=4 ∨ c.val=8 → ∀u : Bool,∀j : Fin 4,
      (c.val+u.toNat).testBit j.val=
        if j.val=0 then !(c.val+(!u).toNat).testBit j.val
        else (c.val+(!u).toNat).testBit j.val := by decide
  have g := Clash.codes (Clash.gap k)
  intro j l
  have q := f ⟨Clash.entrance (Clash.gap k),by omega⟩ g b ⟨j,l⟩
  have v := h j l
  dsimp only at q
  rw [Clash.code] at v
  rw [Clash.code,Bool.not_not,q,v]
  split
  next a =>
    rw [a,Int.natCast_zero,Int.add_zero]
    exact (show ∀u v : Bool,u≠v → (!v)=u by decide) _ _ e.1
  next a => exact (e.2 _ (by omega)).symm

variable (p : CTS.Program) (w : Word) (r : Nat → Nat) (k n : Nat)

theorem edge (u : Nat) :
    let t := date p w r k
    Rightmost (veto p w r k n (t+u)) (run (put p w r k n) (t+u)) (site p w r k n+↑u) := by
  dsimp only [veto,edit]
  rw [if_neg (by omega),Nat.add_sub_cancel_left,run_add]
  exact (Port.edge ..).after u

theorem report (size : 3≤k) (m : Nat) :
    let x := put p w r k n
    let z := veto p w r k n
    let t := date p w r k
    let j := site p w r k n
    let d := after k m
    let b := (line p w k).headD false
    run x t j=b ∧ z t=Beam.veto x t j ∧
    (Welcome.seen x ↔ b=true) ∧
    (Clash.Entry (run x (t+d)) (j+↑d) ↔ b=true) ∧
    ((∃s,Welcome.five (fun u => z u 73) s) ↔ b=false) ∧
    (Clash.Entry (z (t+d)) (j+↑d) ↔ b=false) := by
  have h := station p w r k n
  have u := recurring p w r k n size m
  have v := diagnostic p w r k n
  have z := altered (edge p w r k n (after k m)) u
  refine ⟨h.1,v.1,h.2.2.1,Clash.marker u,?_,?_⟩
  · rw [v.2,h.2.2.1]
    simp
  rw [Clash.marker z]
  simp

theorem identical {p' : CTS.Program} {w' : Word} {r' : Nat → Nat}
    (a : date p w r k=date p' w' r' k)
    (b : (line p w k).headD false≠(line p' w' k).headD false) :
    run (put p' w' r' k n) (date p' w' r' k)=
      Beam.veto (put p w r k n) (date p w r k) (site p w r k n) := by
  funext i
  rw [Beam.veto,face,face]
  unfold site
  rw [a]
  split
  next e =>
    simp only [e,Int.lt_irrefl,↓reduceIte]
    exact (show ∀u v : Bool,u≠v → v= !u by decide) _ _ b
  next e => simp [e]

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay
