import Rule30.CompassBellApertureSevenSoundProjection

/-! After loading, the literal moving computation follows
a Tide trajectory with the same lengths and exact later states.
No additional source hypotheses are needed. -/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Transfer
open SparseTag
open Rotor.Front.Pair.Compass.Queue.Flare.Focus.Path renaming state → sourceAt

def index (n : Nat) := Tide.index (4*(n+1)) n
def rank (n : Nat) := Tide.rank (4*(n+1)) n
def stage (n : Nat) (b : Bool) :=
  Ratio.stage (if b then 3*(n+1) else 2*(n+1)) (if b then n+1 else 2*(n+1))
def classic (n : Nat) (b : Bool) := Tide.raw (List.replicate (4*(n+1)) false) n b

theorem ordinary (n : Nat) (b : Bool) :
    Depth.Walk (CTS.initial SparseTag.program (classic n b)) (14*(8*(n+1)+2)) (stage n b) := by
  have a := Tide.prelude (List.replicate (4*(n+1)) false) n b
  rw [List.length_replicate] at a
  rw [show 14*(8*(n+1)+2)=14*(4*(n+1))+Ratio.size n by unfold Ratio.size;omega]
  cases b
  · have e : Ratio.size n=Depth.size (2*(n+1)) (2*(n+1)) := by
      unfold Ratio.size Depth.size;omega
    rw [e];exact a.compose (Depth.initial _ false)
  exact a.compose (Ratio.initial n)

theorem long (n : Nat) : 14*(8*(n+1)+2)≤index n := by
  have e := (Tide.lower (4*(n+1)) n).1
  unfold Tide.size Ratio.size at e
  unfold index
  omega

namespace Data
variable (a : Data) (p : Nat) (b : Bool)

theorem loading (l : p≤a.m) :
    Depth.Walk (CTS.initial SparseTag.program (a.raw p b)) a.size (stage a.n b) := by
  have g := Depth.Walk.pass (a.load p b l)
  rw [a.full p b l] at g
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at g
  · rw [show 4*a.m-2*a.m=2*a.m by omega] at g;exact g
  rw [show 4*a.m-3*a.m=a.m by omega] at g
  exact g

theorem after (l : p≤a.m) {i : Nat} (g : a.size≤i) :
    sourceAt SparseTag.program (a.raw p b) i=sourceAt SparseTag.program (classic a.n b) i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le g
  change SparseTag.At _ _=SparseTag.At _ _
  rw [SparseTag.plus,SparseTag.plus,(a.loading p b l).1]
  exact congrArg (fun z => SparseTag.At z k) (ordinary a.n b).1.symm

theorem early (l : p≤a.m) {i : Nat} (g : i<a.size) :
    ¬CTS.halted (sourceAt SparseTag.program (a.raw p b) i) ∧
    ¬Mark (sourceAt SparseTag.program (a.raw p b) i) := by
  have e : (stage a.n b).tape≠[] := by
    intro h
    have z := congrArg List.length h
    simp [stage,Ratio.stage,atPhase,lineSize,Depth.line,Depth.arm,Depth.count] at z
    omega
  exact ⟨(a.loading p b l).live e i g,(a.loading p b l).2 i g⟩

theorem path (l : p≤a.m) : Rotor.Front.Pair.Compass.Queue.Flare.Couple.Path SparseTag.target (a.raw p true) (index a.n) := by
  intro i h
  by_cases u : i<a.size
  · exact a.early p true l u
  have g := Tide.path (List.replicate (4*a.m) false) a.n
  rw [List.length_replicate] at g
  change ¬CTS.halted (sourceAt SparseTag.program (a.raw p true) i) ∧ ¬Mark (sourceAt SparseTag.program (a.raw p true) i)
  rw [a.after p true l (Nat.le_of_not_lt u)]
  exact g _ h

theorem generated (l : p≤a.m) :
    sourceAt SparseTag.program (a.raw p true) (index a.n)=atPhase 3 (Ratio.payload a.n) := by
  rw [a.after p true l (long a.n)]
  have h := Tide.generated (List.replicate (4*a.m) false) a.n
  rw [List.length_replicate] at h
  exact h

theorem sustained (l : p≤a.m) (i : Nat) :
    ¬CTS.halted (sourceAt SparseTag.program (a.raw p false) i) ∧ ¬Mark (sourceAt SparseTag.program (a.raw p false) i) := by
  by_cases u : i<a.size
  · exact a.early p false l u
  rw [a.after p false l (Nat.le_of_not_lt u)]
  exact Tide.sustained _ _ _

theorem recurring (l : p≤a.m) (i : Nat) :
    ∃j≥i,Tide.writes (sourceAt SparseTag.program (a.raw p false) j) := by
  obtain ⟨j,g,h⟩ := Tide.recurring (List.replicate (4*a.m) false) a.n (i+a.size)
  exact ⟨j,by omega,by rw [a.after p false l (by omega)];exact h⟩

theorem source (l : p≤a.m) :
    Reaches (CTS.initial SparseTag.program (a.raw p b)) ↔ b=true := by
  cases b
  · exact iff_of_false (fun ⟨i,g⟩ => (a.sustained p l i).2 g) (by decide)
  apply iff_of_true _ rfl
  refine ⟨index a.n,?_⟩
  change Mark (sourceAt SparseTag.program _ _)
  rw [a.generated p l]
  exact ⟨rfl,rfl⟩

end Data
end Rule30.Watched.Control.Seven.Edge.Sound.Transfer
