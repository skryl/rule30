import Rule30.DoubleRelayBobbinTrackSoloFixed
import Rule30.DoubleRelayBobbinTrackWitness

/-! One integer, one bit per command and one stationary site. Changing one generated sample flips the later physical read and cuts off all future reports, with no constraint on the subsequent observations. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

open Locator.Probe (field east seed beginAt begin_iff)
open Witness (stream edited inspectAt)
variable {p : CTS.Program} {r u B i s : Nat} {w : Word} {C D : Column} {f : End.Code}

theorem first (e : beginAt C r=true) (d : beginAt C u=true) : r=u := by
  have h := begin_iff.mp e
  have a := begin_iff.mp d
  rcases Nat.lt_trichotomy r u with l|l|l
  · exact False.elim (Bool.false_ne_true ((a.2 r l).symm.trans h.1))
  · exact l
  exact False.elim (Bool.false_ne_true ((h.2 u l).symm.trans a.1))

theorem splice (h : s≤Queue.stamp p w) :
    let y := run (seed p w) s
    let r := Queue.stamp p w-s
    beginAt (column y) r=true ∧ run y r=field p (east p) w :=
  ⟨(Locator.Probe.armed h).mpr (Nat.add_sub_of_le h),
    by rw [←run_add,Nat.add_sub_of_le h,Locator.Probe.arrived]⟩

/-- No further assumptions on D. A disagreement on one generated
symbol suppresses all reports from the changed bit onwards. -/
theorem exact_cut (a : f.accept w) (live : ∀n,Retry.tape p w n≠[])
    (h : s≤Queue.stamp p w) (l : w.length≤i) (B : Nat) :
    let C := column (run (seed p w) s)
    let d := Queue.stamp p w-s+date p (east p) i
    (∀k<d,D k=C k) → D d≠C d →
      (hear p f D B=true ↔ B<d ∧ hear p f C B=true) := by
  intro C d u v
  by_cases k : B<d
  · rw [causal (C:=D) (D:=C) (B:=B) (fun j z => u j (by omega)),and_iff_right k]
  refine ⟨?_,fun r => False.elim (k r.1)⟩
  intro b
  let r := Queue.stamp p w-s
  obtain ⟨m,o⟩ := splice h
  have j : r<d := Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt (bound p (east p) i).1)
  have m' : beginAt D r=true := by
    have q := begin_iff.mp m
    rw [begin_iff,u r j]
    exact ⟨q.1,fun z x => (u z (Nat.lt_trans x j)).trans (q.2 z x)⟩
  obtain ⟨x,_,y,t⟩ := heard.mp b
  rw [first y m'] at t
  have eq (z : Nat) : C (r+z)=column (field p (east p) w) z := by
    unfold C r
    rw [column,run_add,o]
    rfl
  have j' := silent (D:=fun k => D (r+k)) (g:=east p) (B:=B-r) a live l
    (fun x z => (u (r+date p (east p) x) (Nat.add_lt_add_left (later p (east p) z) _)).trans (eq _))
    (fun z => v (z.trans (eq _).symm)) (by unfold d at k;unfold r;omega)
  exact False.elim (Bool.false_ne_true (j'.symm.trans t))

namespace Fixed
open Latch.Script (program board)
open Locator.Fixed (raw)
variable {m : Nat} (q : Bobbin.Script.Table m) (c : Bobbin.Script.State m)
local notation "W" => Latch.Script.tape q c
local notation "T" => Queue.stamp program W
local notation "X" => board q c
local notation "G" => east program

/-- One physical site edit at any generated symbol simultaneously
changes the later moving head read and permanently disarms the
stationary detector, even when the recording began during preparation. -/
theorem cut (e : s≤T) (l : (W).length≤i) :
    let y := run (raw q c) s
    let d := T-s+date program G i
    (∀j,edited y d d j≠run y d j ↔ j=0) ∧
    (∃t,Contact.Open program.size (Queue.data program).length X i t ∧
      let u := T-s+inspectAt program i t
      d<u ∧ (run y u (↑u-↑d)=false ↔ (Retry.tape program W i).head?=some true) ∧
        edited y d u (↑u-↑d)≠run y u (↑u-↑d)) ∧
    ∀B,hear program decoder (stream y d) B=true ↔ B<d ∧ hear program decoder (column y) B=true := by
  intro y d
  obtain ⟨u,v,h⟩ := Witness.changed y d
  have a : ∀n,Retry.tape program W n≠[] := (Latch.Script.correct q c).ongoing
  refine ⟨u,?_,fun B => exact_cut (accepts q c) a e l B v h⟩
  obtain ⟨t,o⟩ := Contact.opens (p:=program) (w:=W) (n:=i) (a i)
  have r := Witness.soon o (a i) l (Locator.Probe.east_le program)
  have b : d<T-s+inspectAt program i t := Nat.add_lt_add_left r _
  refine ⟨t,o,b,?_,Witness.eastward _ (Nat.le_of_lt b)⟩
  dsimp only
  have b' : run y (T-s)=field program G W := (splice e).2
  rw [run_add,b',show (↑(T-s+inspectAt program i t:Nat):Int)-↑d=
    ↑(inspectAt program i t)-↑(date program G i) by unfold d;omega]
  exact Witness.reading o G
end Fixed

end Rule30.DoubleRelay.Bobbin.Track.Solo
