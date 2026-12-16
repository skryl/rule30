import Rule30.CopperAltoStock

/-! Every aligned physical return on the original unedited row realizes the same measurement as the supplied-pulse comparison orbit. The control bit itself is present at site −3. -/
namespace Rule30.Copper.Alto
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}
open HiddenTile.Holly (Held width data batch)
open HiddenTile.Holly.Home.Nine (place placed)
open Routing.Op (LeftEq)
variable {u v' : Nat → Bool} {m : Meter.Slot} {x y : Row}

theorem unload (h : ready x u m) : ∃z,
    Held z (Meter.block (stock (later u 1))) (Meter.phase m) ∧ x=Meter.setPin z (u 0) := by
  let z : Row := fun j => if j<0 then Meter.block (stock (later u 1)) j else x j
  refine ⟨z,⟨fun j l => if_pos l,?_⟩,?_⟩
  · intro i l
    rw [show z (0+↑i)=x (0+↑i) from if_neg (by omega)]
    exact h.word _ l
  funext j
  by_cases l : j<0
  · rw [h.base.trans (fixed u) j l,load,Meter.setPin,Meter.setPin,
      show z j=Meter.block (stock (later u 1)) j from if_pos l]
  rw [Meter.setPin,if_neg (by omega),show z j=x j from if_neg l]

theorem step (h : ready x u m) :
    ready (run x 524288) (later u 1) (Meter.tick (u 0) m) := by
  obtain ⟨z,a,rfl⟩ := unload h
  exact Meter.blockHeld (y:=stock (later u 1)) (m:=m) a _

private theorem common {a b : Row} {p : Bool} {m : Meter.Slot}
    (h : Held a (Meter.block x) (Meter.phase m))
    (g : Held b (Meter.block y) (Meter.phase m)) :
    Solo.output (Meter.setPin a p)=Solo.output (Meter.setPin b p) := by
  let z := fun s => batch (List.replicate 4 327684)
    (Meter.payload 0 (Meter.guide Meter.middle (Meter.last s)))
  have l : Meter.inline a (z x) (Meter.phase m) := h
  have r : Meter.inline b (z y) (Meter.phase m) := g
  have w : 8≤HiddenTile.Holly.width (Meter.phase m) := (by decide : ∀s : Meter.Slot,8≤HiddenTile.Holly.width (Meter.phase s)) m
  have A := (Meter.received l p).append (Meter.wordHeld l p)
  have B := (Meter.received r p).append (Meter.wordHeld r p)
  unfold Solo.output
  exact congr (congr (congrArg Solo.classify
    ((A 19 (by omega)).symm.trans (B 19 (by omega))))
      (((A.after (m:=15) 5 (by omega)) 14 (by decide)).symm.trans
        ((B.after (m:=15) 5 (by omega)) 14 (by decide))))
      (((A.after (m:=13) 7 (by omega)) 12 (by decide)).symm.trans
        ((B.after (m:=13) 7 (by omega)) 12 (by decide)))

theorem shows (h : ready x u m) (g : Meter.Ready y m) :
    Solo.output x=Solo.output (Meter.setPin y (u 0)) := by
  obtain ⟨z,a,rfl⟩ := unload h
  exact common (x:=stock (later u 1)) (y:=Meter.stock) (m:=m) a g.installed

def frame (x : Row) (n : Nat) := run x (524288*n)

theorem lockstep (h : ready x u m) (g : Meter.Ready y m) (n : Nat) :
    ∃s,ready (frame x n) (later u n) s ∧ Meter.Ready (rounds y u n) s := by
  induction n with
  | zero =>
    rw [zero_tail]
    exact ⟨m,h,g⟩
  | succ n ih =>
    obtain ⟨s,l,r⟩ := ih
    have q := step l
    rw [step_tail,show later u n 0=u n from rfl] at q
    rw [frame,Nat.mul_succ,run_add,rounds]
    exact ⟨_,q,r.after _⟩

def observation (x : Row) (n : Nat) := Solo.output (frame x n)

theorem same_meter (h : ready x u m) (g : Meter.Ready y m) :
    observation x=Solo.observations y u := by
  funext n
  obtain ⟨s,l,r⟩ := lockstep h g n
  have a := shows l r
  rw [show later u n 0=u n from rfl] at a
  exact a

theorem physical (h : ready x u m) (n : Nat) : frame x n (-3)= !(u n) := by
  obtain ⟨s,l,_⟩ := lockstep h
    (show Meter.Ready _ m from placed Meter.stock (Meter.phase m)) n
  exact input l

end Rule30.Copper.Alto
