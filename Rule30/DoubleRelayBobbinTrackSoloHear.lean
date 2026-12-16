import Rule30.DoubleRelayBobbinTrackSoloMark

/-! The complete causal listener, including a self-triggered start on the easternmost active site of the unedited row. The specification's bounded searches are equivalent to reporting only on the isolated query dates. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

open Locator.Probe (field east seed beginAt)

/-- Test just before the update and release only after verifying the
incoming stride. The register also names the moving date as P*z. -/
def pulse (p : CTS.Program) (g : Nat) (f : End.Code) (C : Column) (n : Nat) :=
  lit f (drive p g f C n) && decide (drive p g f C (n+1)≠2)

def report (p : CTS.Program) (g : Nat) (f : End.Code) (C : Column) (B : Nat) :=
  (List.range (B+1)).any fun n => decide (B=date p g n) && pulse p g f C n

def hear (p : CTS.Program) (f : End.Code) (C : Column) (B : Nat) :=
  (List.range (B+1)).any fun r =>
    beginAt C r && report p (east p) f (fun i => C (r+i)) (B-r)

variable {p : CTS.Program} {g i n t s B : Nat} {w v P : Word}
  {C D : Column} {f : End.Code}

theorem reported :
    report p g f C B=true ↔ ∃n,B=date p g n ∧ pulse p g f C n=true := by
  simp only [report,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  exact exists_congr (fun n => ⟨And.right,fun h =>
    ⟨by rw [h.1];exact Nat.lt_succ_of_lt (bound p g n).1,h⟩⟩)

theorem isolated :
    report p g f C (date p g n)=pulse p g f C n := by
  apply Bool.eq_iff_iff.mpr
  rw [reported]
  refine ⟨?_,fun h => ⟨n,rfl,h⟩⟩
  rintro ⟨m,e,u⟩
  rcases Nat.lt_trichotomy m n with l|l|l
  · exact False.elim ((Nat.ne_of_lt (later p g l)) e.symm)
  · rwa [←l]
  exact False.elim ((Nat.ne_of_lt (later p g l)) e)

theorem past (h : ∀j,date p g j≤B → C (date p g j)=D (date p g j)) :
    report p g f C B=report p g f D B := by
  apply Bool.eq_iff_iff.mpr
  rw [reported,reported]
  refine exists_congr (fun n => and_congr_right (fun r => ?_))
  have l : ∀i<n+1,C (date p g i)=D (date p g i) := by
    intro i u
    apply h
    rw [r]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with k|k
    · exact Nat.le_of_lt (later p g k)
    rw [k];exact Nat.le_refl _
  rw [pulse,pulse,sparse f l,sparse f (n:=n) (fun i k => l i (by omega))]

theorem silent (a : f.accept w) (live : ∀n,Retry.tape p w n≠[])
    (l : w.length≤i) (u : ∀j<i,D (date p g j)=column (field p g w) (date p g j))
    (v : D (date p g i)≠column (field p g w) (date p g i)) (b : date p g i≤B) :
    report p g f D B=false := by
  apply Bool.eq_false_iff.mpr
  rw [Ne,reported]
  rintro ⟨n,d,k⟩
  have r : i≤n := Nat.le_of_not_lt (fun m =>
    Nat.not_lt_of_ge b (d.symm ▸ later p g m))
  rw [pulse,stays (broken a live l u v) (Nat.succ_le_succ r)] at k
  simp at k

theorem heard :
    hear p f C B=true ↔ ∃r≤B,beginAt C r=true ∧
      report p (east p) f (fun i => C (r+i)) (B-r)=true := by
  simp [hear,Nat.lt_succ_iff]

theorem causal (h : ∀i≤B,C i=D i) : hear p f C B=hear p f D B := by
  apply Bool.eq_iff_iff.mpr
  rw [heard,heard]
  refine exists_congr (fun r => and_congr_right (fun l => ?_))
  rw [Locator.Probe.begin_iff,Locator.Probe.begin_iff,h r l,
    past (p:=p) (g:=east p) (B:=B-r) (C:=fun i => C (r+i))
      (D:=fun i => D (r+i)) (fun i j => h _ (by omega))]
  exact and_congr_left' (and_congr_right' (forall_congr' fun i =>
    forall_congr' fun j => by rw [h i (by omega)]))

theorem release (h : s≤Queue.stamp p w) :
    hear p f (column (run (seed p w) s)) B=true ↔
    Queue.stamp p w≤s+B ∧
      report p (east p) f (column (field p (east p) w)) (s+B-Queue.stamp p w)=true := by
  have e (r : Nat) (a : s+r=Queue.stamp p w) :
      (fun i => column (run (seed p w) s) (r+i))=column (field p (east p) w) := by
    funext i
    rw [column,←run_add,←Nat.add_assoc,a,run_add,Locator.Probe.arrived]
    rfl
  rw [heard]
  constructor
  · rintro ⟨j,l,g,d⟩
    have u := (Locator.Probe.armed h).mp g
    rw [e j u,show B-j=s+B-Queue.stamp p w by omega] at d
    exact ⟨by omega,d⟩
  rintro ⟨l,d⟩
  have y := Nat.add_sub_of_le h
  refine ⟨_,show Queue.stamp p w-s≤B by omega,(Locator.Probe.armed h).mpr y,?_⟩
  rwa [e _ y,show B-(Queue.stamp p w-s)=s+B-Queue.stamp p w by omega]

end Rule30.DoubleRelay.Bobbin.Track.Solo
