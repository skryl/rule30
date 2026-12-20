import Rule30.LampStopStationQueue
import Rule30.QuickStopChimeCut

/-!
On the restricted four-bit input 0001 an actual child is written high.
A separate change of that site changes only C among the three gate
inputs and prevents all breaks. Reversing C on its own later also
suppresses the break at the original date.
-/
namespace Rule30.LampStop.Station
open Quick Quick.Stop Quick.Stop.Free Quick.Stop.Free.Port
open Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor (Duet.edit)
open Packet
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 20000000

variable {x : Row} {k n d j z : Nat} {a b c : Bool}

/-- The three physical cells and their result on the next tick. -/
def Contact (f : Recording) (k : Nat) (a b c : Bool) :=
  f (11*k+2) 21=a ∧ f (11*k+2) 22=b ∧ f (11*k+2) 23=c ∧
  f (11*k+3) 22=nand a c

def checkContact (z k : Nat) (a b c : Bool) :=
  let u := evolve (raw z k) 2
  decide (u.testBit 18=a ∧ u.testBit 19=b ∧ u.testBit 20=c ∧ localRule a b c=nand a c)

theorem readContact (h : Primed x) (p : Upper x (27+11*k) z) (q : clear z k=true)
    (v : checkContact z k a b c=true) : Contact (run x) k a b c := by
  have r := (h.path p (by decide) q).2.1
  have w : Has (run x (11*k)) 1 27 (raw z k) := fun i l => (r i l).symm
  have u := w.after (m:=23) 2 (by decide)
  obtain ⟨e,g,m,s⟩ := of_decide_eq_true v
  have l : run x (11*k+2) 21=a := by rw [run_add];exact (u 18 (by decide)).symm.trans e
  have t : run x (11*k+2) 22=b := by rw [run_add];exact (u 19 (by decide)).symm.trans g
  have f : run x (11*k+2) 23=c := by rw [run_add];exact (u 20 (by decide)).symm.trans m
  refine ⟨l,t,f,?_⟩
  rw [show 11*k+3=11*k+2+1 by omega,run,step,show (22:Int)-1=21 by decide,
    show (22:Int)+1=23 by decide,l,t,f,s]

def edit (x : Row) (d j : Nat) := Duet.edit x d (1+↑j)

private theorem revised (h : Primed x) (p : Upper x (27+11*(k-n)+11*n) z)
    (e : eligible x n) (m : d≤11*n) (l : 2^j%2^(20+11*n-d)=0) (r : n≤k)
    (q : clear (Chime.after z d (2^j) (11*n)) (k-n)=true)
    (v : checkContact (Chime.after z d (2^j) (11*n)) (k-n) a b c=true) :
    Contact (edit x d j) k a b c := by
  obtain ⟨w,bits,_⟩ := Chime.transfer h p e m l
  have s := readContact w bits q v
  have same (t : Nat) : run (Chime.restart x d (2^j) (11*n)) (11*(k-n)+t)=
      edit x d j (11*k+t) := by
    rw [Chime.offset _ m,Chime.change,←run_add,edit,Duet.edit,if_neg (by omega),
      show 11*n-d+(11*(k-n)+t)=11*k+t-d by omega]
  unfold Contact at s
  rwa [same 2,same 3] at s

/-- All four pairs of generated inputs occur on one unedited row. -/
theorem allFour :
    Contact (run late) 3 false true false ∧
    Contact (run late) 4 true false false ∧
    Contact (run late) 63 false true true ∧
    Contact (run late) 123 true true true := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    apply readContact late_ready (east _ _)
    all_goals decide +kernel

theorem earlyContact :
    Contact (run (Pairs.start Pairs.early)) 117 true false true ∧
    Contact (edit (Pairs.start Pairs.early) 21 109) 117 false true false ∧
    Contact (edit (Pairs.start Pairs.early) 157 243) 117 true false false := by
  have h : eligible (Pairs.start Pairs.early) 117 := (Pairs.positive Pairs.early rfl).1.2
  refine ⟨readContact (Pairs.ready _) (east _ _) (Pairs.checked Pairs.early).1 (by decide +kernel),?_,?_⟩
  · refine revised (n:=2) (Pairs.ready _) (east _ _)
      (fun i hi => h i (by omega)) ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  refine revised (n:=15) (Pairs.ready _) (east _ _)
    (fun i hi => h i (by omega)) ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

theorem laterContact :
    Contact (run (Pairs.start Pairs.later)) 98 true false true ∧
    Contact (edit (Pairs.start Pairs.later) 3 94) 98 false true false ∧
    Contact (edit (Pairs.start Pairs.later) 169 255) 98 false true false := by
  have h : eligible (Pairs.start Pairs.later) 98 := (Pairs.positive Pairs.later rfl).1.2
  refine ⟨readContact (Pairs.ready _) (east _ _) (Pairs.checked Pairs.later).1 (by decide +kernel),?_,?_⟩
  · refine revised (n:=1) (Pairs.ready _) (east _ _)
      (fun i hi => h i (by omega)) ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  refine revised (n:=16) (Pairs.ready _) (east _ _)
    (fun i hi => h i (by omega)) ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

theorem childContact :
    Contact (run (Port.Queue.start Port.Queue.child)) 56 true true true ∧
    Contact (edit (Port.Queue.start Port.Queue.child) 0 85) 56 false true false ∧
    Contact (edit (Port.Queue.start Port.Queue.child) 98 175) 56 true false false := by
  have h : eligible (Port.Queue.start Port.Queue.child) 56 :=
    (Port.Queue.positive Port.Queue.child rfl).1.2
  refine ⟨readContact (Port.Queue.ready _) (east _ _) (Port.Queue.checked Port.Queue.child).1
    (by decide +kernel),?_,?_⟩
  · refine revised (n:=0) (Port.Queue.ready _) (east _ _)
      (fun i hi => h i (by omega)) ?_ ?_ ?_ ?_ ?_
    all_goals decide +kernel
  refine revised (n:=9) (Port.Queue.ready _) (east _ _)
    (fun i hi => h i (by omega)) ?_ ?_ ?_ ?_ ?_
  all_goals decide +kernel

theorem rightOnly (p : Contact (run x) k true false true) (i : Int) :
    pins x k true false (11*k+2) i=if i=23 then false else run x (11*k+2) i := by
  unfold pins
  rw [if_neg (by omega),Nat.sub_self,run,install,←run_add]
  by_cases f : i=21
  · rw [f,if_pos rfl,if_neg (by decide),p.1]
  by_cases g : i=22
  · rw [g,if_neg (by decide),if_pos rfl,if_neg (by decide),p.2.1]
    rfl
  rw [if_neg f,if_neg g]

theorem rightVeto (h : Primed x) (e : eligible x k)
    (p : Contact (run x) k true false true) :
    (∀ i,pins x k true false (11*k+2) i=
      if i=23 then false else run x (11*k+2) i) ∧
    Primed (pins x k true false (next k)) ∧
    ∀ t<due k+11,pins x k true false t 3=idle t :=
  ⟨rightOnly p,(independent h e true false).2.2 rfl⟩

end Rule30.LampStop.Station
