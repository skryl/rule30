import Rule30.TrackLyricOnset
import Rule30.PentaTollEastStrikeGridHeartbeat

/-! The final heartbeat is recognizable by two positive 4096-bit
comparisons and one later high at the same site. The detector needs
neither a starting phase nor an externally supplied timeout. -/
namespace Rule30.TrackLyric.Interrupt
open HiddenTile.Ivy.Fifo (Word line)
open Penta.Toll.East.StrikeGrid
open Paired (granted)
open Sender (patch input East Frequent)
open DoubleRelay.Bobbin.Track.Latch.Fixed (program)
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 1500

def marker (x : Row) (t : Nat) := Penta.Toll.East.StrikeGrid.single x t ∧ run x (t+524774) (-881)=true

theorem time (v : Word) (t : Nat) :
    let x := Heartbeat.install.row v
    marker x t ↔ ∃j,granted x j ∧ t+524288=524288*j+70515 := by
  dsimp only [marker]
  constructor
  · rintro ⟨s,r⟩
    obtain ⟨k,e,a⟩ := (Heartbeat.pulse v t).mp s
    rw [show t+524774=524288*(k+1)+71001 by omega,Heartbeat.markBit] at r
    obtain ⟨j,l,z⟩ := r
    have : ¬j≤k := fun h => a ⟨j,h,z⟩
    exact ⟨j,z,by omega⟩
  rintro ⟨j,z,l⟩
  have d := z.1
  refine ⟨(Heartbeat.interrupted v z t).mpr ⟨j-1,by omega,by omega⟩,?_⟩
  rw [show t+524774=524288*j+71001 by omega,Heartbeat.markBit]
  exact ⟨j,Nat.le_refl _,z⟩

theorem unique (v : Word) {s t : Nat} (a : marker (Heartbeat.install.row v) s)
    (b : marker (Heartbeat.install.row v) t) : s=t := by
  obtain ⟨j,h,e⟩ := (time v s).mp a
  obtain ⟨k,r,g⟩ := (time v t).mp b
  have := Heartbeat.unique v h r
  omega

theorem signal (v : Word) :
    let x := Heartbeat.install.row v
    (∃t,marker x t) ↔ ∃j,granted x j := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨j,z,_⟩ := (time v t).mp h
    exact ⟨j,z⟩
  rintro ⟨j,z⟩
  have d := z.1
  exact ⟨524288*(j-1)+70515,(time v _).mpr ⟨j,z,by omega⟩⟩

def install := Release.mount Heartbeat.install

theorem literal (aux : Word → Word) (u : Word) :
    East ((install aux).row u) u (aux u) := by
  rw [install,Release.mountRow]
  exact Heartbeat.east (patch u (aux u))

theorem detected (aux : Word → Word) (u : Word) :
    let x := (install aux).row u
    (∃t,marker x t) ↔ ∃j,granted x j := by
  dsimp only
  rw [install,Release.mountRow]
  exact signal (patch u (aux u))

variable {P : CTS.Program} {u : Word} {aux : Word → Word}
    {keep : Nat → Bool} {delay : Nat → Nat}

theorem pulse (q : TrackDuet.Ongoing P u)
    (h : Release.Onset P ((install aux).row u) u.length (aux u).length
      keep delay (granted ((install aux).row u))) (k : Nat) :
    let x := (install aux).row u
    Penta.Toll.East.StrikeGrid.single x (524288*k+70515) ↔
      ¬∃n,keep n=true ∧ (line P u n).length≤10 ∧
        Sender.delivered P x u.length (aux u).length delay n≤k := by
  dsimp only
  rw [←Release.cumulative (literal aux u) q h]
  rw [install,Release.mountRow]
  refine (Heartbeat.pulse (patch u (aux u)) _).trans ?_
  constructor
  · rintro ⟨j,e,g⟩
    have a : k=j := by omega
    subst j
    exact g
  exact fun g => ⟨k,rfl,g⟩

/-- Only the first armed 10 on this particular orbit is constrained.
There is no assumption that the receiver is refreshed at command times. -/
theorem cm2 (p : Two.CM.Table) (s : Two.CM.State) (aux : Word → Word)
    (h : Release.Onset program ((install aux).row (Sender.input p s))
      (Sender.input p s).length (aux (Sender.input p s)).length keep delay
      (granted ((install aux).row (Sender.input p s))))
    (f : Frequent keep) :
    (∃t,marker ((install aux).row (Sender.input p s)) t) ↔ Two.CM.Terminates p s :=
  (detected aux _).trans (Release.decision p s (literal aux _) h f)

end Rule30.TrackLyric.Interrupt
