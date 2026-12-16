import Rule30.QueueDialWeftTime

/-! The first report at site two follows authentic exhaustion. Unequal inputs grow forever with the stationary column still on the clock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Weft
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000


variable (u : Pairs)

theorem equivalent : sameBits u=true ↔ Lace.Mark.Stops u := by
  rw [Lace.Mark.Stops,Lace.Mark.empty,Lace.Mark.agrees]

theorem recurrence (h : sameBits u=false) (t : Nat) :
    tape u t≠[] ∧
    (ForwardLoom.Bobbin.Fifo.read (Lace.Mark.input u) (ForwardLoom.Bobbin.Fifo.stamp (Lace.Mark.input u) (4+3*t))).ones.length=
      10*Lace.Mark.errors u+t*(5*Lace.Mark.errors u) :=
  (Lace.Mark.quietGrowth u 0 (mt (Lace.Mark.agrees u).mpr (by rw [h];decide)) t).2

theorem terminal (h : sameBits u=true) :
    let s := Lace.Mark.endAt u.length
    live bob (Lace.Mark.input u) s ∧ tape u s=[] ∧ visit u s<due u := by
  intro s
  have a := (Lace.Mark.agrees u).mp h
  have b : tape u s=[] := (Lace.Mark.exactEnd u _).mpr ⟨a,Nat.le_refl _⟩
  refine ⟨Lace.Mark.through u s (fun _ => Nat.le_refl _),b,?_⟩
  have g : s=index u+Lace.Mark.width u.length+5 := by
    unfold s index Lace.Mark.endAt Lace.Mark.index Lace.Mark.width;omega
  have z : visit u s≤unit u*size u*160 := by
    rw [exactDate,b,age,g,show Binary.body []=0 from rfl,Nat.pow_add _ _ 5,Nat.pow_add,
      show 2^5=32 by decide,show 2*0+5=5 by decide,Nat.mul_assoc _ 32 5]
    unfold unit size
    rw [Nat.mul_assoc (pace u),Nat.mul_assoc (pace u)]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have t : unit u*(4*size u)≤unit u*(143*blocks u) :=
    Nat.mul_le_mul_left _ (by unfold blocks;omega)
  rw [Nat.mul_left_comm _ 4,Nat.mul_left_comm _ 143] at t
  change 4*(unit u*size u)≤delay u at t
  unfold due opening Lead.due station Lead.station
  unfold delay at *
  omega

theorem route :
    run (row u) (opening u) (place u)=sameBits u ∧
    (sameBits u=true →
      Hit (trace (row u) 2) (due u) ∧ Quiet (probe u) ∧
      Flare.Cut.PulseAt (run (row u) (launch u)) (anchor u) false) ∧
    (sameBits u=false →
      Quiet (trace (row u) 2) ∧ Hit (probe u) (due u) ∧
      ∀s z,z<place u-9 → run (row u) (opening u+5+s) z=
        Flare.bit (38+z+39*↑(opening u+5+s:Nat))) := by
  rw [installed]
  exact Lead.routed bob (Lace.Mark.input u) u (cycles u) 0

theorem fixed : alarm u ↔ Lace.Mark.Stops u := by
  rw [←equivalent,alarm]
  constructor
  · rintro ⟨t,w⟩
    cases h : sameBits u
    · exact False.elim (((route u).2.2 h).1.absent _ w)
    rfl
  exact fun h => ⟨_,((route u).2.1 h).1.first.1⟩

theorem blocked (h : sameBits u=false) (s : Nat) (z : Int) (g : z<anchor u+10) :
    run (row u) (launch u+s) z=Flare.bit (38+z+39*↑(launch u+s:Nat)) := by
  rw [show launch u+s=opening u+5+(23+s) by unfold launch;omega]
  exact ((route u).2.2 h).2.2 _ _ (by unfold place anchor Lead.anchor at *;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Weft
