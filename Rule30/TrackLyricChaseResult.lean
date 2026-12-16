import Rule30.TrackLyricChaseLine
import Rule30.TrackLyricChaseStation
import Rule30.CopperLyreResult

/-! Late listeners for the ordinary Copper Lyre orbit. One positive
observation suffices for each detector separately. A flag is an eight-rule
source event. On this input family it is equivalent to a nonzero input. -/
namespace Rule30.TrackLyric.Chase
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Flare.Drift
open Queue.Flare.Drift.Meet
open Mill (First)
open Copper
set_option Elab.async false
set_option maxHeartbeats 1100000

variable {w u : Word} {j : Nat}

def afterCut (see : Row → Nat → Prop) (x : Row) (cut : Nat) :=
  ∃t,cut≤t ∧ see x t

/-- On the short board, both moving probes first report at the crossing
of a physical eight-cell generated flag. The stationary and bounded probes
first report on arrival at site 2. -/
theorem dates (e : w=Lyre.zeros j++true::u) :
    let x := Lyre.board w
    let n := w.length
    let p := 2*n+j+1
    Lyre.Mark w (n+j) ∧ (∀i<n+j,¬Lyre.Mark w i) ∧
    Lyre.Mark w (2*n+j) ∧ Lyre.Matches x w 0 (2*n+j) ∧ Lyre.record x 0 p=150 ∧
    First (signal x) (trial p) ∧ First (high x) (trial p) ∧
    First (flash x) (endTime p) ∧ snapshot x (endTime p)=22 ∧
    First (monitor x) (endTime p-11) ∧ First (report x) (endTime p) := by
  have s := Lyre.choose e
  have a := Lyre.onset e
  have b := Lyre.later e
  exact ⟨a.1,a.2,b.1,b.2.2,Lyre.marked s (by omega) (by omega),
    firstFlag s (by omega),firstBit s (by omega),onsetFlash s,firstWord s,
    onsetMonitor s,onsetNeedle s⟩

/-- The delay estimate uses raw ticks and applies for every padding, even zero. -/
theorem deadlines (e : w=Lyre.zeros j++true::u) (pad d : Nat) :
    let x := Lyre.bank pad w
    let D := endTime (pad+j+1)
    (∃t,D+d≤t ∧ t≤D+d+d/2+52 ∧ flash x t) ∧
    (∃t,D+d≤t ∧ t+11≤D+d+d/2+52 ∧ monitor x t) ∧
    (∃t,D+d≤t ∧ t≤D+d+d/2+56 ∧ report x t) := by
  have h := dueWave (Lyre.transmit pad e)
  exact ⟨flashes h d,recurs h d,reports h d⟩

/-- A guaranteed arithmetic subsequence of exact captures, without a
claim that later captures are fresh source events. -/
theorem reappear (e : w=Lyre.zeros j++true::u) (pad k : Nat) :
    let x := Lyre.bank pad w
    let t := trial (pad+j+1)+span (pad+w.length)*k
    high x t ∧ signal x t := by
  have z := trains (Lyre.transmit pad e) (by omega) k
  rw [List.length_append,show (Lyre.zeros pad).length=pad by simp [Lyre.zeros]] at z
  exact z

/-- Arbitrary cutoff, including tick zero, arbitrary padding, all words.
Each detector is independently necessary and sufficient. -/
theorem listeners (w : Word) (pad cut : Nat) :
    let x := Lyre.bank pad w
    let P := ∃i,Lyre.Mark w i
    (P ↔ afterCut flash x cut) ∧ (P ↔ afterCut monitor x cut) ∧
    (P ↔ afterCut report x cut) ∧ (P ↔ afterCut high x cut) ∧
    (P ↔ afterCut signal x cut) := by
  dsimp only
  rcases Lyre.casesWord w with g|⟨j,u,e⟩
  · have no : ¬∃i,Lyre.Mark w i := by
      rw [g];rintro ⟨i,f⟩;exact Lyre.absent _ _ f
    have rest : Lyre.bank pad w=Mill.Socket.bare := by rw [g];exact Lyre.motionless _ _
    rw [rest]
    exact ⟨iff_of_false no (fun ⟨t,_,m⟩ => dark t m),
      iff_of_false no (fun ⟨t,_,m⟩ => still t m),
      iff_of_false no (fun ⟨t,_,m⟩ => constant t m),
      iff_of_false no (fun ⟨t,_,m⟩ => vacant t m),
      iff_of_false no (fun ⟨t,_,m⟩ => ordinary t m)⟩
  have yes : ∃i,Lyre.Mark w i := ⟨_,(Lyre.onset e).1⟩
  obtain ⟨⟨a,l,_,f⟩,⟨b,r,_,m⟩,⟨c,v,_,q⟩⟩ := deadlines e pad cut
  have z := reappear e pad cut
  exact ⟨iff_of_true yes ⟨a,by omega,f⟩,iff_of_true yes ⟨b,by omega,m⟩,
    iff_of_true yes ⟨c,by omega,q⟩,iff_of_true yes ⟨_,later _ _ _,z.1⟩,
    iff_of_true yes ⟨_,later _ _ _,z.2⟩⟩

end Rule30.TrackLyric.Chase
