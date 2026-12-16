import Rule30.CompassQueueFlareDriftGridLive

/-! One readout and one fixed column for both kinds of mark and for the nonempty cycle. The alarm needs no readout. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Bell.Crest.Scan.Relay (Contact)
set_option Elab.async false

variable {x : Row} {p q i n t m j : Nat} {b : Bool}

open Scan (aphase zeros pairs turn turn_even turn_step pairs_end zeros_end spin Next high_one high_zero source)
open Duet (Cfg)
variable {w : Word} {k : Nat}

def printed (m : Nat) (x : Row) (j : Nat) := display m (run x (sampleTime m x j))

theorem full (l : i≤m) (b : Bool) :
    let w := variant m i b
    let x := both.row w
    let k := limit m i b
    (∀j≤k,printed m x j=Scan.source w j) ∧
    First (fun j => CTS.halted (Scan.source w j)) k ∧
    First (fun j => CTS.halted (printed m x j)) k ∧
    Hit (trace x 2) (sampleTime m x k) ∧
    First (double (trace x 2)) (date k) := by
  dsimp only
  have o : ∀j≤limit m i b,printed m (both.row (variant m i b)) j=Scan.source (variant m i b) j := by
    intro j e
    rw [printed,timeMarked l e]
    exact (marked l e).1
  have f : First (fun j => CTS.halted (Scan.source (variant m i b) j)) (limit m i b) := by
    cases b
    · exact exhaustion l
    exact (Scan.exactly l).1
  rw [timeMarked l (Nat.le_refl _)]
  refine ⟨o,f,⟨?_,?_⟩,(release l b).first,(release l b).report⟩
  · dsimp only;rw [o _ (Nat.le_refl _)];exact f.1
  intro j e
  dsimp only;rw [o _ (by omega)];exact f.2 _ e

theorem forever (m : Nat) :
    let w := pairs (m+1)
    let x := both.row w
    Quiet (trace x 2) ∧
      ∀j,printed m x j=Scan.source w j ∧ ¬CTS.halted (printed m x j) := by
  dsimp only
  rw [idle]
  refine ⟨Mill.Socket.neutral,fun j => ?_⟩
  rw [printed,timeLive,(quietRead m j).1]
  exact ⟨rfl,((Scan.forever m).2 j).1⟩

def allowed (w : Word) := (∃m,w=pairs (m+1)) ∨ ∃m i b,i≤m ∧ w=variant m i b

theorem intrinsic (a : allowed w) :
    (∃t,double (trace (both.row w) 2) t) ↔
      Halts CTS.next CTS.halted (CTS.initial Duet.table w) := by
  rcases a with ⟨m,rfl⟩|⟨m,i,b,l,rfl⟩
  · exact iff_of_false (fun ⟨t,e⟩ => (forever m).1.absent _ e)
      (fun ⟨j,h⟩ => ((Scan.forever m).2 j).1 h)
  exact iff_of_true ⟨_,(full l b).2.2.2.2.1⟩ ⟨_,(full l b).2.1.1⟩

def writtenMark (b : Bool) : Word := if b then [false,false,true] else [false]

theorem front (l : i≤m) (b : Bool) :
    let x := both.row (variant m i b)
    let seen := printed m x
    let j := 2*m+2+2*i
    seen (2*m+2)=Scan.low (pairs i ++ (writtenMark b ++ pairs (m-i))) ∧
    seen j=Scan.low (writtenMark b ++ pairs m) ∧
    seen (j+1)=Scan.high ((writtenMark b).tail ++ pairs m) := by
  dsimp only
  have f := (full l b).1
  have z : 2*m+2+2*i+1≤limit m i b := by unfold limit span Scan.span;split <;> omega
  rw [f _ (by omega),f _ (by omega),f _ z]
  cases b
  · have r := returns l
    rw [List.append_assoc,show 2*m+3+2*i=2*m+2+2*i+1 by omega] at r
    exact r
  have r := Scan.generated l
  dsimp only [Scan.front] at r
  rw [Scan.read_marked l (by unfold Scan.span;omega),
    Scan.read_marked l (by unfold Scan.span;omega),
    Scan.read_marked l (by unfold Scan.span;omega)] at r
  exact ⟨r.1,r.2.1,r.2.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Grid
