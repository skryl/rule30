import Rule30.CompassBellApertureSevenFuse
import Rule30.CompassBellApertureSevenQuay

/-!
A real negative input and arbitrarily many generated misses.
One tagged digit seeds the western block. The leading flag
is copied at each tick, and its wave advances one digit.
-/
namespace Rule30.Watched.Control.Seven.Edge.Flare
open Harbor (detector)
open Fuse (preload)
open Quay (phase)

def cold (t : Nat) := Harbor.rail ((7+t)%15) 143
def driver : Quay.Driver where
  fill b := b
  issue t b := if b then Harbor.clock (t.val+1) else cold (t.val+1)

abbrev Device := Quay.Processor driver
def machine : Device := Well.engine (Quay.profile driver) Spring.swap

def track (m : Nat) (b : Bool) : Quay.Track driver where
  pulse u := if b ∧ Fuse.due m≤u then Harbor.clock u else cold u
  width := Fuse.due m
  positive := by unfold Fuse.due;omega
  flags i := b && decide (Fuse.due m≤i)
  shift := by intro i h;simp [driver,h,show Fuse.due m≤i+1 by omega]
  issue := by
    intro t
    have e : cold ((Quay.phase t).val+1)=cold (t+1) := by
      simp only [cold,Quay.phase,show (7+(15+t%15+1))%15=(7+(t+1))%15 by omega]
    simp [driver,e,Quay.update]

def source (m : Nat) (b : Bool) := Quay.initial machine (track m b) Fuse.east

theorem port (b : Bool) : (Well.port machine b).val=b.toNat := by
  let t := Well.scanner machine
  change (t.position 0 (Well.Token.ticket b))%t.size=b.toNat
  rw [Nat.mod_eq_of_lt (t.inside _ _),Tag.Table.position,
    show t.boundary 0=0 by rfl,Nat.zero_add]
  cases b <;> rfl

theorem period : (Well.scanner machine).program.size=260000 := by
  have h (σ : Device) : (Well.scanner σ).program.size=σ.symbols.length*8 := rfl
  rw [h,show machine.symbols=Well.alphabet by rfl,Well.alphabetLength]

theorem placed (m : Nat) (b : Bool) : Quay.Placed (preload m b) Fuse.east := by
  intro i
  have f : preload m b (1+↑i)=Fuse.base (1+↑i) := (Fuse.fit m b).2 0 (by omega) _ (by omega)
  rw [f,Fuse.initial,Fuse.baseWhole,Control.right]

theorem dormant (j : Nat) :
    run Fuse.base j 0=cold j ∧ (j%15=13 → run Fuse.base j 3=false) ∧
      ¬detector.fires (run Fuse.base j) := by
  rw [Fuse.base,←run_add]
  refine ⟨?_,?_,Spark.silent _⟩
  · obtain ⟨y,h⟩ := Spark.phase (4+j)
    rw [h,show 3+(4+j)=7+j by omega];rfl
  intro l
  obtain ⟨y,h⟩ := Spark.phase (4+j)
  rw [h,show (3+(4+j))%15=5 by omega]
  change Harbor.rail 5 140=false
  decide +kernel

theorem changed (m : Nat) :
    ∃ y,run (preload m true) (Fuse.due m)=flip (Spark.wall 3 y) 0 := by
  rw [(Fuse.fit m true).1,Fuse.target,Fuse.startTime]
  obtain ⟨y,h⟩ := Spark.waiting (m+1)
  exact ⟨y,by rw [h];rfl⟩

theorem ready (m : Nat) : Harbor.Ready (run (preload m true) (15*(m+1))) true := by
  obtain ⟨y,h⟩ := changed m
  rw [show 15*(m+1)=Fuse.due m+4 by unfold Fuse.due;omega,run_add,h]
  exact Spark.ready _

theorem early (m : Nat) (b : Bool) {j : Nat} (h : j<15*(m+1)) :
    run (preload m b) j 0=(track m b).pulse j ∧
    (j%15=13 → run (preload m b) j 3=false) ∧
    ¬detector.fires (run (preload m b) j) := by
  cases b
  · rw [Fuse.original]
    exact dormant _
  by_cases u : j<Fuse.due m
  · have q := (Fuse.fit m true).2 j (by omega)
    rw [q 0 (by omega),q 3 (by omega)]
    exact ⟨by simpa [track,Nat.not_le_of_gt u] using (dormant j).1,(dormant j).2.1,
      Fuse.before m true u⟩
  obtain ⟨y,f⟩ := changed m
  have l : j-Fuse.due m<4 := by unfold Fuse.due;omega
  have offset : Fuse.due m=15*m+11 := rfl
  refine ⟨?_,?_,?_⟩
  · rw [show (track m true).pulse j=Harbor.clock j by simp [track,Nat.le_of_not_lt u]]
    have k : Harbor.clock j=Harbor.clock (11+(j-Fuse.due m)) := by
      rw [Harbor.clock,Harbor.clock,show (11+(j-Fuse.due m))%15=j%15 by unfold Fuse.due;omega]
    have r := Spark.four (Spark.east y) (j-Fuse.due m) (by omega)
    rw [←Spark.edited,←f,←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt u)] at r
    rw [r,k]
    rfl
  · intro p
    rw [show j=Fuse.due m+2 by unfold Fuse.due;omega,run_add,f,Spark.edited,
      Spark.four _ _ (by decide)]
    have v := Harbor.moveMatch (n:=14) 2 (Spark.initial16 y) 2 (by decide)
    exact v
  have z := Spark.early y l
  rw [←f,←run_add,Nat.add_sub_of_le (Nat.le_of_not_lt u)] at z
  exact z

end Rule30.Watched.Control.Seven.Edge.Flare
