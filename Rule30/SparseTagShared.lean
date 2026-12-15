import Rule30.SparseTagExtract

/-!
A full construction for the sparse table, with linear patch size.
The passive reader uses the actual first operands to recover the
source input. The detector needs no reader, age or rerunning.
-/
namespace Rule30.SparseTag.Shared

open HiddenTile.Curtain (detector)
open Plan.Target (window)

def depth (n t : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => if age n (d+1)=t then d+1 else depth n t d

theorem recoveredDepth (n d m : Nat) (a : d≤m) : depth n (age n d) m=d := by
  induction m with
  | zero => rw [depth];omega
  | succ m ih =>
    rw [depth]
    by_cases z : d=m+1
    · subst d;rw [if_pos rfl]
    rw [if_neg (Nat.ne_of_gt (increasing n d (m+1) (by omega))),ih (by omega)]

def observe (v : Bits) : Option Frame :=
  if enough v then
    let (w,t) := retrieve v
    some (stage w (depth w.length t t))
  else none

theorem reading {w : Bits} {d : Nat} (p : prior w d) (r : Nat) :
    observe (window (snapshot w d) r)=
      if enough (window (snapshot w d) r) then some (stage w d) else none := by
  unfold observe
  split
  · rename_i h
    rw [found p h]
    simp only [recoveredDepth w.length d _ (show d≤age w.length d by unfold age Preview.age;omega)]
  rfl

theorem eventually {w : Bits} {d : Nat} (p : prior w d) {r : Nat}
    (l : sufficient w d≤r) : observe (window (snapshot w d) r)=some (stage w d) := by
  rw [reading p,if_pos (enoughEventually w d l)]

theorem unique {w : Bits} {d r : Nat} (p : prior w d) {v : Frame}
    (a : observe (window (snapshot w d) r)=some v) : v=stage w d := by
  rw [reading p] at a
  split at a
  · exact (Option.some.inj a).symm
  contradiction


def Rel (s : Frame) (x : Row) :=
  ∃ w d, prior w d ∧ s=stage w d ∧ x=snapshot w d

def ticks (s : Frame) :=
  if target.sees s.q s.cells then 560000*(64*s.cells.length+200)
  else span s.cells.length

theorem ticksPos (s : Frame) : 0<ticks s := by
  unfold ticks span Preview.span
  split <;> omega


theorem onTime {w : Bits} {d : Nat} (p : prior w d) (a : target.reports (stage w d)) :
    ∃ j≤ticks (stage w d), detector.fires (run (snapshot w d) j) := by
  have f := reachesAt a
  have g := timely p f
  obtain ⟨t,h,l,b⟩ := (installed w).first f
  refine ⟨t-age w.length d,?_,?_⟩
  · unfold Plan.Target.reports at a
    rw [ticks,if_pos a,SparseTag.width]
    have c := cost w
    have e := budget w.length
    have v : w.length≤cells w.length d := by
      unfold cells
      have k := Nat.pow_pos (n:=d) (by decide : 0<7)
      exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_mul_of_pos_left _ k)
    omega
  rw [snapshot,←run_add,Nat.add_sub_of_le (by omega)]
  exact h.1

theorem offTime {w : Bits} {d : Nat} (p : prior w d) (a : ¬target.reports (stage w d)) :
    run (snapshot w d) (ticks (stage w d))=snapshot w (d+1) ∧
      ∀ j<ticks (stage w d), ¬detector.fires (run (snapshot w d) j) := by
  unfold Plan.Target.reports at a
  rw [ticks,if_neg a,SparseTag.width]
  constructor
  · rw [snapshot,snapshot,step,run_add]
  intro j l hit
  rw [snapshot,←run_add] at hit
  have u := (installed w).correct.mpr ⟨_,hit⟩
  obtain ⟨t,f,b,_⟩ := (installed w).first u
  have k := f.2 _ hit
  have x := timely (past p a) u
  rw [step] at x
  omega

def construction : target.Construction (id : Bits → Bits) where
  enc := code
  det := detector
  Rel := Rel
  init := by
    intro w
    refine ⟨w,0,fun _ h => by omega,rfl,?_⟩
    rw [snapshot,start];rfl
  read := observe
  complete := by
    rintro s x ⟨w,d,p,rfl,rfl⟩
    exact ⟨sufficient w d,eventually p (Nat.le_refl _)⟩
  sound := by
    rintro s x ⟨w,d,p,rfl,rfl⟩ r v h
    exact unique p h
  ticks := ticks
  positive := ticksPos
  hit := by
    rintro s x ⟨w,d,p,rfl,rfl⟩ a
    exact onTime p a
  advance := by
    rintro s x ⟨w,d,p,rfl,rfl⟩ a
    have g := offTime p a
    exact ⟨⟨w,d+1,past p a,rfl,g.1⟩,g.2⟩

theorem viaPlan (w : Bits) :
    Reaches (CTS.initial program w) ↔ detector.eventually (code.row w) :=
  construction.correct w

theorem nonregular :
    ¬Rotor.Front.Pair.Compass.Ring.Peak.Color.regular
      (fun w => detector.eventually (code.row w)) :=
  SparseTag.nonregular (fun _ _ => (viaPlan _).symm)

end Rule30.SparseTag.Shared
