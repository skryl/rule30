import Rule30.DoubleRelayBobbinTrackSoloMoorWest

/-! The all-tick listener recovers the common western origin from two successive apertures. It starts at the very first high and depends only on past and present samples, even on invalid recordings. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Moor
open Drift (pack wait offset Allowed seen sentinel data)
open Locator.Probe (east field)
open Retry.Sparse hiding answer prior date

open Locator.Probe (beginAt begin_iff)

def notice (p : CTS.Program) (f : End.Code) (C : Column) (n : Nat) :=
  lit f (memory p f C n).z && decide ((memory p f C (n+1)).z≠2)

def hear (p : CTS.Program) (f : End.Code) (C : Column) (B : Nat) :=
  (List.range (B+1)).any fun r => beginAt C r &&
    (List.range (B+1)).any fun n => decide (B=r+data p n) && notice p f (fun i => C (r+i)) n

variable {p : CTS.Program} {i n r B : Nat} {C D : Column} {f : End.Code}

theorem heard :
    hear p f C B=true ↔ ∃r,beginAt C r=true ∧
      ∃n,B=r+data p n ∧ notice p f (fun j => C (r+j)) n=true := by
  simp only [hear,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨r,_,b,k,_,y⟩
    exact ⟨r,b,k,y⟩
  rintro ⟨r,b,k,h,v⟩
  have e : k<data p k := (bound p (east p) k).1
  exact ⟨r,by omega,b,k,by omega,h,v⟩

theorem reload (h : beginAt C r=true) :
    hear p f C B=true ↔ ∃n,B=r+data p n ∧ notice p f (fun j => C (r+j)) n=true := by
  rw [heard]
  constructor
  · rintro ⟨s,k,y⟩
    rwa [first k h] at y
  exact fun z => ⟨r,h,z⟩

theorem sparse (f : End.Code) (h : ∀j<data p n,C j=D j) :
    memory p f C n=memory p f D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : data p n<data p (n+1) := later p (east p) (Nat.lt_succ_self n)
    rw [memory,memory,ih (fun i k => h i (Nat.lt_trans k e)),
      h _ (Nat.lt_trans (Drift.schedule p n).1 e),h _ e]

theorem past (f : End.Code) (h : ∀j≤data p n,C j=D j) :
    notice p f C n=notice p f D n := by
  rw [notice,notice,memory,memory,
    sparse f (p:=p) (C:=C) (D:=D) (n:=n) (fun i k => h i (Nat.le_of_lt k)),
    h _ (Nat.le_of_lt (Drift.schedule p n).1),h _ (Nat.le_refl _)]

theorem causal (h : ∀j≤B,C j=D j) : hear p f C B=hear p f D B := by
  apply Bool.eq_iff_iff.mpr
  rw [heard,heard]
  refine exists_congr (fun r => ?_)
  by_cases t : r≤B
  · have first_eq : beginAt C r=true ↔ beginAt D r=true := by
      rw [begin_iff,begin_iff,h r t]
      exact and_congr_right' (forall_congr' fun i => forall_congr' fun z => by rw [h i (by omega)])
    rw [first_eq]
    refine and_congr_right' (exists_congr fun n => and_congr_right (fun y => ?_))
    rw [past (p:=p) (n:=n) (C:=fun j => C (r+j)) (D:=fun j => D (r+j)) f
      (fun j u => h _ (by omega))]
  have l (n : Nat) : B≠r+data p n := by omega
  simp [l]

theorem dark_after (e : (memory p f C i).z=2) (l : i≤n) : (memory p f C n).z=2 := by
  induction l with
  | refl => exact e
  | step _ ih => rw [memory,update];dsimp only;rw [ih,dark]

theorem reject {u w : Word} (b : Fits u w) (a : f.accept w)
    (live : ∀n,Retry.tape p w n≠[]) (l : w.length≤i)
    (h : ∀j<data p i,D j=seen p (delay u w) w j)
    (e : D (data p i)≠seen p (delay u w) w (data p i)) (m : i≤n) : notice p f D n=false := by
  have k : (memory p f D (i+1)).z=2 := by
    rw [memory,sparse f h,h _ (Drift.schedule p i).1,Bool.eq_not_of_ne e]
    exact reject_data b a live i l
  simp [notice,dark_after k (Nat.succ_le_succ m)]

end Moor

end Rule30.DoubleRelay.Bobbin.Track.Solo
