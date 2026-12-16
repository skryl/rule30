import Rule30.DoubleRelayBobbinTrackSoloDriftRun

/-! A causal self-starting detector at all ordinary ticks, including every intermediate sample. A single corrupt data aperture disarms it even in the presence of arbitrary later timing or data errors. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

namespace Drift
open Locator.Probe (east field)
open Retry.Sparse hiding answer prior date

open Locator.Probe (beginAt begin_iff)

def fire (p : CTS.Program) (f : End.Code) (C : Column) (n : Nat) :=
  lit f (memory p f C n).z && decide ((memory p f C (n+1)).z≠2)

/-- At each ordinary tick, accept only on the second aperture of a
rank whose first and second samples gave a valid transition. -/
def hear (p : CTS.Program) (f : End.Code) (C : Column) (B : Nat) :=
  (List.range (B+1)).any fun r => beginAt C r &&
    (List.range (B+1)).any fun n => decide (B=r+data p n) && fire p f (fun i => C (r+i)) n

variable {p : CTS.Program} {d n i r B : Nat} {w : Word} {f : End.Code} {C D : Column}

theorem heard :
    hear p f C B=true ↔ ∃r,beginAt C r=true ∧
      ∃n,B=r+data p n ∧ fire p f (fun j => C (r+j)) n=true := by
  simp only [hear,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨r,_,b,k,_,y⟩
    exact ⟨r,b,k,y⟩
  rintro ⟨r,b,k,u,v⟩
  have e : k<data p k := (bound p (east p) k).1
  exact ⟨r,by omega,b,k,by omega,u,v⟩

theorem reload (h : beginAt C r=true) :
    hear p f C B=true ↔ ∃n,B=r+data p n ∧ fire p f (fun j => C (r+j)) n=true := by
  rw [heard]
  constructor
  · rintro ⟨s,k,y⟩
    rwa [first k h] at y
  exact fun z => ⟨r,h,z⟩

theorem sparse (f : End.Code) (h : ∀i<n,C (sentinel p i)=D (sentinel p i) ∧ C (data p i)=D (data p i)) :
    memory p f C n=memory p f D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨u,v⟩ := h n (Nat.lt_succ_self _)
    rw [memory,memory,ih (fun i l => h i (by omega)),u,v]

theorem causal (h : ∀j≤B,C j=D j) : hear p f C B=hear p f D B := by
  have aux (U V : Column) (l : ∀j≤B,U j=V j) (k : hear p f U B=true) :
      hear p f V B=true := by
    obtain ⟨s,a,n,t,u⟩ := heard.mp k
    have b := begin_iff.mp a
    have e : ∀i<n+1,U (s+sentinel p i)=V (s+sentinel p i) ∧ U (s+data p i)=V (s+data p i) := by
      intro i h
      have z := (schedule p i).1
      have m : data p i≤data p n := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with g|g
        · exact Nat.le_of_lt (later p (east p) g)
        exact Nat.le_of_eq (congrArg (data p) g)
      exact ⟨l _ (by omega),l _ (by omega)⟩
    refine heard.mpr ⟨s,begin_iff.mpr ⟨(l s (by omega)).symm.trans b.1,
      fun j r => (l j (by omega)).symm.trans (b.2 j r)⟩,n,t,?_⟩
    have x := sparse (p:=p) (C:=fun i => U (s+i)) (D:=fun i => V (s+i)) f e
    have y := sparse (p:=p) (C:=fun i => U (s+i)) (D:=fun i => V (s+i)) f
      (n:=n) (fun i g => e i (by omega))
    rwa [fire,x,y] at u
  exact Bool.eq_iff_iff.mpr ⟨aux _ _ h,aux _ _ (fun j y => (h j y).symm)⟩

theorem dark_after (e : (memory p f C i).z=2) (l : i≤n) : (memory p f C n).z=2 := by
  induction l with
  | refl => exact e
  | step _ ih => rw [memory,update];dsimp only;rw [ih,dark]

theorem reject (b : Allowed d) (a : f.accept w) (live : ∀n,Retry.tape p w n≠[])
    (l : w.length≤i) (u : ∀j<data p i,D j=seen p d w j)
    (v : D (data p i)≠seen p d w (data p i)) (m : i≤n) : fire p f D n=false := by
  have eq : memory p f D i=memory p f (seen p d w) i := by
    apply sparse
    intro j e
    have z : data p j<data p i := later p (east p) e
    exact ⟨u _ (Nat.lt_trans (schedule p j).1 z),u _ z⟩
  have r : (memory p f D (i+1)).z=2 := by
    rw [memory,eq,u _ (schedule p i).1,Bool.eq_not_of_ne v]
    exact reject_data b a live i l
  simp [fire,dark_after r (Nat.succ_le_succ m)]

end Drift

end Rule30.DoubleRelay.Bobbin.Track.Solo
