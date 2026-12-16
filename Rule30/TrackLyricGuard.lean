import Rule30.TrackLyricRelease
import Rule30.TrackLyricWait

/-! A physical startup guard. In slot n the register is set but the
pin stays quiet. In slot n+1 the marker is visible at site 5 and
the register is reset. Only later grants can open the latch. -/
namespace Rule30.TrackLyric.Guard
open HiddenTile.Ivy.Fifo (Word)
open Penta.Toll.East.StrikeGrid
open Sender (patch input East Frequent banner)
open Release (mount Shows Before requested)
open DoubleRelay.Bobbin.Track.Latch.Fixed (program)
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 1500

def control (n i : Nat) : Memory.Command :=
  if i=n then (4,15) else if i≤n+1 then (4,0) else Latch.program i

def gate (n : Nat) (x : Row) (j : Nat) := n+2≤j ∧ Latch.granted x j

theorem repeats (n : Nat) : Controller.Repeats (control n) (n+2) 14 := by
  refine ⟨by decide,fun i e => ?_⟩
  have r := Latch.periodic.2 i (Nat.zero_le i)
  rw [control,control,if_neg (by omega),if_neg (by omega),
    if_neg (by omega),if_neg (by omega),r]

theorem write (n i : Nat) (x : Row) (q : Bool) :
    Memory.write (control n i) q (Memory.pickup x i)=true ↔
      i=n ∨ n+2≤i ∧ (q=true ∨ Latch.granted x i) := by
  have one : ∀q b,Memory.write (4,15) q b=true := by decide +kernel
  have zero : ∀q b,Memory.write (4,0) q b=false := by decide +kernel
  rw [control]
  split
  · rename_i h
    simp only [one,h,true_or]
  split
  · rename_i a b
    simp [zero,a,show ¬n+2≤i by omega]
  rename_i a b
  simp only [(Latch.behavior x i q).1,a,false_or,show n+2≤i by omega,true_and]

theorem admission (n i : Nat) (x : Row) (q : Bool) :
    Memory.test (control n i) q (Memory.pickup x i)=true ↔
      n+2≤i ∧ Memory.write (control n i) q (Memory.pickup x i)=true := by
  have mute : ∀m q b,Memory.test (4,m) q b=false := by decide +kernel
  rw [control]
  split
  · simp [mute,show ¬n+2≤i by omega]
  split
  · simp [mute,show ¬n+2≤i by omega]
  simp only [(Latch.behavior x i q).2,show n+2≤i by omega,true_and]

theorem saved (n : Nat) (x : Row) (i : Nat) :
    Memory.register (control n) x false i=true ↔ i=n+1 ∨ ∃j,j<i ∧ gate n x j := by
  induction i with
  | zero => simp [Memory.register]
  | succ i ih =>
    rw [Memory.register,write,ih]
    constructor
    · rintro (e|⟨l,(e|⟨j,r,z⟩)|b⟩)
      · exact .inl (by omega)
      · omega
      · exact .inr ⟨j,by omega,z⟩
      exact .inr ⟨i,by omega,l,b⟩
    rintro (e|⟨j,l,a,b⟩)
    · exact .inl (by omega)
    refine .inr ⟨by omega,?_⟩
    by_cases e : j=i
    · subst j;exact .inr b
    exact .inl (.inr ⟨j,by omega,a,b⟩)

theorem enabled (n : Nat) (x : Row) (i : Nat) :
    Memory.event (control n) x false i=true ↔ ∃j,j≤i ∧ gate n x j := by
  rw [Memory.event,admission,←Memory.register,saved]
  constructor
  · rintro ⟨l,e|⟨j,b,g⟩⟩
    · omega
    exact ⟨j,by omega,g⟩
  rintro ⟨j,b,g⟩
  have := g.1
  exact ⟨by omega,.inr ⟨j,by omega,g⟩⟩

def receiver (n : Nat) := Memory.install (control n) false (n+2) 14

theorem display (n : Nat) (u : Word) :
    Shows ((receiver n).row u) (gate n ((receiver n).row u)) := by
  have h := Memory.unedited (repeats n) false u
  intro t
  refine ((h.2.1 t).trans (h.2.2 t)).trans ?_
  apply exists_congr
  exact fun i => and_congr Iff.rfl (enabled n _ i)

theorem marker (n : Nat) (u : Word) (i : Nat) (l : i≤n+1) :
    let x := (receiver n).row u
    run x (524288*i+69537) 5=decide (i=n+1) ∧
    run x (524288*i+69556) (-8)=false ∧ ¬Penta.Toll.East.StrikeGrid.single x (524288*i+70515) := by
  let x := (receiver n).row u
  have no : ¬∃j,j≤i ∧ gate n x j := by
    rintro ⟨j,l',a,_⟩;omega
  have h := (Memory.unedited (repeats n) false u).1 i
  refine ⟨h.2.1.trans ?_,h.2.2.2.trans ?_,?_⟩
  · apply Bool.eq_iff_iff.mpr
    rw [saved,decide_eq_true_eq]
    exact ⟨fun e => e.elim id (fun ⟨j,b,r⟩ => (no ⟨j,by omega,r⟩).elim),Or.inl⟩
  · exact Bool.eq_false_iff.mpr (fun e => no ((enabled n x i).mp e))
  intro s
  obtain ⟨k,e,j,b,g⟩ := (display n u _).mp s
  exact no ⟨j,by omega,g⟩

end Rule30.TrackLyric.Guard
