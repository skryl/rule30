import Rule30.DoubleRelayBobbinTrackLatchBellStream
import Rule30.ForwardLoomB75MeterTrack

/-! A four-cell output of the B75 meter presents every residue modulo
seven at an edited return and an eighth symbol at every quiet return.
This is an observer on aligned returns of an externally pulsed meter. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Holly (data batch)
open ForwardLoom.B75
set_option Elab.async false

def unpack (idle a b c : Bool) :=
  if idle then 7 else [1,6,4,5,0,3,2][a.toNat+2*b.toNat+4*c.toNat]?.getD 7

def sample (x : Row) := unpack (x (-2)) (x (-1)) (x 5) (x 6)

private theorem bits (m : Meter.Slot) (p : Bool) :
    let a := Packet.evolve (Plan.Packed.join 1 19 (Meter.code p) (data (Meter.phase m))) 1
    unpack (a.testBit 16) (a.testBit 17) (a.testBit 23) (a.testBit 24)=
      if p then 524288*m.val%7 else 7 := by decide +revert +kernel

variable {x : Row} {m : Meter.Slot} {D : Nat → Nat}

theorem read (g : Meter.Ready x m) (p : Bool) :
    sample (run (Meter.setPin x p) 1)=if p then 524288*m.val%7 else 7 := by
  let z := batch (List.replicate 4 327684) (Meter.payload 0 (Meter.guide Meter.middle
    (Meter.last Meter.stock)))
  have h : Meter.inline x z (Meter.phase m) := g.installed
  have w : 8≤HiddenTile.Holly.width (Meter.phase m) := (by decide : ∀u : Meter.Slot,8≤HiddenTile.Holly.width (Meter.phase u)) m
  have a := ((Meter.received h p).append (Meter.wordHeld h p)).after (m:=25) 1 (by omega)
  refine Eq.trans ?_ (bits m p)
  unfold sample
  exact congr (congr (congr (congrArg unpack (a 16 (by decide)).symm)
    (a 17 (by decide)).symm) (a 23 (by decide)).symm) (a 24 (by decide)).symm

theorem quiet (g : Meter.Ready x m) : sample (run x 1)=7 := by
  have t := read g false
  rw [g.pins.2.1] at t
  exact t

def output (x : Row) (D : Nat → Nat) (i : Nat) :=
  sample (run (Meter.setPin (Meter.visit x D (i+1)) true) 1)

theorem meter (u : Meter.Schedule D) (g : Meter.Ready x (Meter.slot 0)) (i : Nat) :
    output x D i=digit D i := by
  obtain ⟨_,a⟩ := u.ready g i
  have z : Meter.Ready (Meter.visit x D (i+1)) (Meter.slot (Meter.distance D i/524288)) :=
    (a.gap _ (u.spacing i).1 (u.spacing i).2).1
  rw [output,read z,if_pos rfl]
  change 524288*(Meter.distance D i/524288%7)%7=Meter.distance D i%7
  rw [Nat.mul_mod_mod,Nat.mul_div_cancel' (u.spacing i).2]

theorem between (u : Meter.Schedule D) (g : Meter.Ready x (Meter.slot 0)) (i d : Nat)
    (l : 0<d) (e : 524288 ∣ d) (_f : d<Meter.distance D i) :
    sample (run (Meter.setPin (Meter.visit x D i) true) (d+1))=7 := by
  obtain ⟨_,a⟩ := u.ready g i
  rw [run_add]
  exact quiet (a.gap d l e).1

theorem before (g : Meter.Ready x (Meter.slot 0)) (d : Nat) (e : 524288 ∣ d)
    (_f : d<D 0) : sample (run x (d+1))=7 := by
  obtain ⟨n,rfl⟩ := e
  rw [run_add]
  exact quiet (g.wait n)

variable {P v : Word} {r : Nat → Nat} {H : Prop}

theorem aligned (e : Honest P v r) (launch : Bool) :
    Meter.Schedule (dates P v launch r) := by
  constructor
  · intro i
    cases launch
    · exact (Meter.aligned (Meter.latchWide _) _ _).aligned _
    exact Nat.dvd_trans (Meter.divides (Meter.latchWide P)) (Nat.dvd_mul_right _ _)
  intro i
  obtain ⟨n,a⟩ : ∃n,r (i+1)=r i+1+n :=
    ⟨r (i+1)-(r i+1),Nat.add_sub_of_le (e i).2.2.1 |>.symm⟩
  unfold dates
  rw [a]
  clear a
  induction n with
  | zero => exact Clock.rising _ _ _ _
  | succ n ih => exact Nat.lt_trans ih (Clock.rising _ _ _ _)

theorem measured (t : Tuned P) (h : Emitter P v H) (e : Honest P v r)
    (g : Meter.Ready x (Meter.slot 0)) (launch : Bool) (n : Nat) :
    (∃i,n≤i ∧ pattern (output x (dates P v launch r)) i) ↔ H := by
  rw [show output x (dates P v launch r)=digit (dates P v launch r) from
    funext (meter (aligned e launch) g)]
  exact detection t h e launch n

theorem recurring (t : Tuned P) (h : Emitter P v H) (e : Honest P v r)
    (g : Meter.Ready x (Meter.slot 0)) (launch : Bool) :
    (∃n,∀k,pattern (output x (dates P v launch r)) (n+k) ↔ k%4=0) ↔ H := by
  rw [show output x (dates P v launch r)=digit (dates P v launch r) from
    funext (meter (aligned e launch) g)]
  exact cadence t h e launch

end Rule30.DoubleRelay.Bobbin.Track.Latch.Bell
