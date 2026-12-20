import Rule30.GridRevisitVisitDuetClock

/-!
Find the first occurrence of 1?1?1 on x=t, starting at tick zero.
Ten ticks after its last high the first writing is complete, and
42 ticks after that the second writing is complete. The same search
works on all twenty programs at all input sizes.
-/
namespace Rule30.Grid.Revisit.Visit.Duet
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
set_option maxHeartbeats 22000000
set_option maxRecDepth 13000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {n i j a r : Nat} {q : Phase4} {b : Bool}
variable {s : Tape} {u : Program}
open Logic (Six chunk)
open Command (rhythm)
variable {t : Nat}

def pulse (x : Row) (t : Nat) := run x t ↑t
def signal (x : Row) (t : Nat) :=
  pulse x t=true ∧ pulse x (t+2)=true ∧ pulse x (t+4)=true
def First (x : Row) (t : Nat) :=
  signal x t ∧ ∀s<t, ¬signal x s

theorem atSite (i a : Nat) (u : Program) (l : t≤12*i+458) :
    pulse (picture i a u) t=
      ((rhythm t && (which u || decide (t≠12*i+453))) || decide (t=12*i+458)) := by
  obtain ⟨h,d⟩ := loaded i u (side 0 true a)
  obtain ⟨g,m⟩ := arrive (by unfold Saturate.cut;omega) h d
  have e : Saturate.cut i+696=ray i-1+1 := by unfold ray;omega
  rw [e] at g m
  have f := clock (which u) g m l
  rw [←run_eq] at f
  have z (t : Nat) (j : Int) : run (picture i a u) t j=
      run (row (board i a u)) t (j-↑(ray i-1:Nat)) := by
    induction t generalizing j with
    | zero => rfl
    | succ t ih =>
      rw [run,run,step,step,ih,ih,ih,
        show j-1-↑(ray i-1:Nat)=j-↑(ray i-1:Nat)-1 by omega,
        show j+1-↑(ray i-1:Nat)=j-↑(ray i-1:Nat)+1 by omega]
  rw [pulse,z]
  simpa only [atTime,Cascade.frame,Int.zero_add] using f

theorem sparse (t : Nat) : (rhythm t && rhythm (t+2) && rhythm (t+4))=false := by
  have e : ∀j : Fin 12,(rhythm j.val && rhythm (j.val+2) && rhythm (j.val+4))=false :=
    by decide +kernel
  have f := e ⟨t%12,by omega⟩
  simp only [rhythm,Nat.mod_mod,show (t%12+2)%12=(t+2)%12 by omega,
    show (t%12+4)%12=(t+4)%12 by omega] at f
  exact f

theorem earliest (i a : Nat) (u : Program) : First (picture i a u) (12*i+454) := by
  constructor
  · rw [signal,atSite _ _ _ (by omega),atSite _ _ _ (by omega),atSite _ _ _ (by omega)]
    simp [rhythm,show (12*i+454)%12=10 by omega,show (12*i+454+2)%12=0 by omega,
      show 12*i+454+4=12*i+458 from rfl]
    decide
  intro s l h
  have high (r : Nat) (k : r<12*i+458) (p : pulse (picture i a u) r=true) :
      rhythm r=true := by
    rw [atSite _ _ _ (by omega),decide_eq_false (show r≠12*i+458 by omega),Bool.or_false,
      Bool.and_eq_true] at p
    exact p.1
  have e := sparse s
  rw [high _ (by omega) h.1,high _ (by omega) h.2.1,high _ (by omega) h.2.2] at e
  contradiction

theorem report (i a : Nat) (b : Bool) (v : Selector)
    (h : First (picture i a (choose b v)) t) :
    let x := picture i a (choose b v)
    Effect (raw x (t+14)) (raw x (t+56)) (a+i) (second v) := by
  have f := earliest i a (choose b v)
  have w : t=12*i+454 := by
    rcases Nat.lt_trichotomy t (12*i+454) with l|l|l
    · exact False.elim (f.2 t l h.1)
    · exact l
    exact False.elim (h.2 _ l f.1)
  rw [w]
  exact (execute i a b v).2

end Rule30.Grid.Revisit.Visit.Duet
