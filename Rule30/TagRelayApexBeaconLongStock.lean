import Rule30.TagRelayApexBeaconLongTable
import Rule30.TagRelayApexSelvedgeWideCode
import Rule30.TagRelayApexSelvedgeWideCone

/-! Finite table sequences use fixed stock on both sides. An additional 24 multiples of 101 reader spins preserve the stock phase while providing enough room for the same long alarm word. The short replay suffix is certified for every complete observed window. -/
namespace Rule30.TagRelay.Apex.Beacon.Long
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Fixed (tone baseline)
set_option Elab.async false

open Sixteen.Switch (Table)

def commands (fs : List Table) := fs.map Bridge.compile
def value (fs : List Table) (i : Nibble) := fs.foldl (fun j f => f j) i
def event (fs : List Table) (i : Nibble) (t : Nat) :=
  ∃n,n≤fs.length ∧ t=541678*n+2109 ∧ value (fs.take n) i=5

theorem evaluation (fs : List Table) (i : Nibble) :
    Sequence.size (commands fs)=541678*fs.length ∧ Sequence.eval (commands fs) i=value fs i := by
  induction fs generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons f fs ih =>
    rw [show commands (f::fs)=Bridge.compile f::commands fs by rfl,Sequence.size,
      Sequence.eval,(ih i).1,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact ⟨rfl,(ih (f i)).2⟩

theorem logical (fs : List Table) (i : Nibble) (t : Nat) :
    Seen (commands fs) i t ↔ event fs i t := by
  constructor
  · rintro ⟨u,v,e,a,b⟩
    obtain ⟨f,g,rfl,rfl,rfl⟩ := List.map_eq_append_iff.mp e
    change t=Sequence.size (commands f)+2109 at a
    change Sequence.eval (commands f) i=5 at b
    rw [(evaluation f i).1] at a
    rw [(evaluation f i).2] at b
    exact ⟨f.length,by simp,a,by rw [List.take_left];exact b⟩
  rintro ⟨n,h,rfl,l⟩
  refine ⟨commands (fs.take n),commands (fs.drop n),?_,?_,?_⟩
  · rw [commands,commands,commands,←List.map_append,List.take_append_drop]
  · rw [(evaluation _ i).1,List.length_take_of_le h]
  rw [(evaluation _ i).2,l]

variable {x : Row} {fs : List Table} {i : Nibble}

theorem installed (g : Selvedge.Wide.Installed x 24 (commands fs) i) (dense : Bool) (t : Nat) :
    test count dense x t ↔ event fs i t := by
  have h := (Selvedge.Wide.aligned 24 (commands fs)).1
  have u : 2424≤Selvedge.Wide.adjust 24 (commands fs) := by
    unfold Selvedge.Wide.adjust
    omega
  rw [←logical]
  refine finite (m:=count) (k:=Selvedge.Wide.adjust 24 (commands fs)) (cs:=commands fs) g
    (by unfold length count;omega) (by unfold count;omega) ?_ _ _
  intro c l
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp l
  exact complete f

theorem board (fs : List Table) (dense : Bool) (i : Nibble) (t : Nat) :
    test count dense (Selvedge.Wide.board 24 (commands fs) i) t ↔ event fs i t :=
  installed (fs:=fs) (Selvedge.Wide.initial _ _ _) _ _

def encode (fs : List Bool → List Table) (i : List Bool → Nibble) :=
  Selvedge.Wide.encode (fun _ => 24) (fun w => commands (fs w)) i

theorem encoded (fs : List Bool → List Table) (i : List Bool → Nibble)
    (w : List Bool) (dense : Bool) (t : Nat) :
    test count dense ((encode fs i).row w) t ↔ event (fs w) (i w) t :=
  installed (fs:=fs w) (Selvedge.Wide.encoded (fun _ => 24) _ i w) dense t

theorem replay (fs : List Table) (i : Nibble) (dense : Bool) (t : Nat)
    (l : t+length count≤Selvedge.Wide.endTime 24 (commands fs)+2421) :
    test count dense (Selvedge.Wide.segment 24 (commands fs) i Selvedge.Wide.lower) t
      ↔ event fs i t := by
  rw [←board fs dense i]
  unfold test
  apply forall_congr'
  intro j
  by_cases q : j<length count
  · rw [Selvedge.Wide.column _ _ _ _ (by omega)]
  simp only [q,false_implies]

end Rule30.TagRelay.Apex.Beacon.Long
