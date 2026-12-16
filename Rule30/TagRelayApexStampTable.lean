import Rule30.TagRelayApexStampRun
import Rule30.TagRelayApexBeaconLongStock

/-! The same simultaneous strip recognizes all phase-five visits, including visit zero and the last state before release. It applies to any changing sequence of full sixteen-state maps. -/
namespace Rule30.TagRelay.Apex.Stamp
open HiddenTile.Holly.Home.Sixteen (Nibble Ready span code)
open Beacon Beacon.Long
set_option Elab.async false

open Sixteen.Switch (Table)

def detector := marker (aperture Long.count)
def visit (fs : List Table) (i : Nibble) (t : Nat) :=
  ∃n,n≤fs.length ∧ t=541678*n ∧ Long.value (fs.take n) i=5

theorem size : detector.start= -149961 ∧ detector.pattern.length=149990 := by
  constructor
  · rfl
  unfold detector marker
  rw [List.length_ofFn]
  rfl

theorem ready (f : Table) : Marked Long.count (Bridge.compile f) := by
  have d : Bridge.gap (Bridge.script f)=43639 := by
    rw [Bridge.gap,Bridge.script,(Sixteen.Switch.geometry _).2]
  intro x y g
  change Ready x (Bridge.drive (Bridge.script f) y) 5 at g
  rw [Bridge.drive,Cross.issue,d] at g
  exact marks g (by decide)

variable {x : Row} {f : Nat → Table} {fs : List Table} {i : Nibble}

theorem tables (g : Ready x (Stream.tape (Long.program f) 0) i) (t : Nat) :
    detector.fires (run x t) ↔ ∃n,t=541678*n ∧ Long.state f i n=5 := by
  unfold detector
  rw [stream (m:=Long.count) g (fun n => Long.complete (f n)) (fun n => ready (f n))]
  apply exists_congr
  intro n
  rw [(Long.computed f i n).1,(Long.computed f i n).2]

theorem execute (f : Nat → Table) (i : Nibble) (t : Nat) :
    detector.fires (run (Stream.input (Long.program f) i) t) ↔
    ∃n,t=541678*n ∧ Long.state f i n=5 :=
  tables (f:=f) (HiddenTile.Holly.Home.Sixteen.placed _ _) t

theorem installed (g : Selvedge.Wide.Installed x 24 (Long.commands fs) i) (t : Nat) :
    detector.fires (run x t) ↔ visit fs i t := by
  have h := (Selvedge.Wide.aligned 24 (Long.commands fs)).1
  have u : 2424≤Selvedge.Wide.adjust 24 (Long.commands fs) := by
    unfold Selvedge.Wide.adjust
    omega
  have a : ∀c,c∈Long.commands fs → Long.Fits Long.count c := by
    intro c l
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp l
    exact Long.complete q
  have b : ∀c,c∈Long.commands fs → Marked Long.count c := by
    intro c l
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp l
    exact ready q
  unfold detector
  rw [finite (m:=Long.count) (k:=Selvedge.Wide.adjust 24 (Long.commands fs))
    (cs:=Long.commands fs) g (by unfold Long.length Long.count;omega)
    (by unfold Long.count;omega) a b,Long.logical]
  simp only [Long.event,visit,Nat.add_right_cancel_iff]

theorem board (fs : List Table) (i : Nibble) (t : Nat) :
    detector.fires (run (Selvedge.Wide.board 24 (Long.commands fs) i) t) ↔ visit fs i t :=
  installed (fs:=fs) (Selvedge.Wide.initial _ _ _) _

theorem encoded (fs : List Bool → List Table) (i : List Bool → Nibble)
    (w : List Bool) (t : Nat) :
    detector.fires (run ((Long.encode fs i).row w) t) ↔ visit (fs w) (i w) t :=
  installed (fs:=fs w) (Selvedge.Wide.encoded (fun _ => 24) _ i w) t

theorem replay (fs : List Table) (i : Nibble) (t : Nat)
    (l : t+145995≤Selvedge.Wide.landing 24 (Long.commands fs)) :
    detector.fires (run (Selvedge.Wide.segment 24 (Long.commands fs) i Selvedge.Wide.lower) t)
      ↔ visit fs i t := by
  rw [←board fs i t]
  unfold detector
  rw [fires,fires]
  apply forall_congr'
  intro j
  by_cases q : -(aperture Long.count:Int)≤j
  · have e : aperture Long.count=149961 := rfl
    rw [Selvedge.Wide.cone _ _ _ _ _ (by omega)]
  simp only [q,false_implies]

end Rule30.TagRelay.Apex.Stamp
