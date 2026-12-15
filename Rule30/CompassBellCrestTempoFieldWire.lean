import Rule30.CompassBellCrestTempoFieldJoin

namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Exit
open Restart (Past Bits)
open Port (port dock center extent contact)

def margin (k : Nat) := 9*k+80
def origin (n k : Nat) := port n-1+↑k

def chain (n : Nat) : Nat → Row
  | 0 => dock false true n
  | k+1 => paint (origin n (k+1)) (chain n k)

def Shell (x : Row) (n k : Nat) := ∀i<origin n k,x i=chain n k i

def Trace (x : Row) (n k : Nat) (z : Row) (p : Int) :=
  Shell x n k ∧ West z p ∧ Same x (origin n k) z p

variable {x z : Row} {n k d : Nat} {p : Int}

theorem before (n k : Nat) : origin n (k+1)-1=origin n k := by unfold origin;omega

theorem Shell.ready (h : Shell x n (k+1)) :
    Fitted x (origin n (k+1)) (chain n k) := by
  intro i hi
  rw [h i hi,chain]

theorem Shell.next (h : Shell x n (k+1)) : Shell (run x 8) n k := by
  have e := h.ready.next
  rwa [before] at e

theorem Shell.flip (h : Shell x n k) {i : Int} (l : origin n k≤i) :
    Shell (Five.Stock.flip x i) n k := by
  intro u hu
  rw [Five.Stock.flip,if_neg (by omega),h _ hu]

theorem Shell.low (h : Shell x n (k+1)) : run x 8 (origin n k)=false := by
  let j := origin n (k+1)
  obtain ⟨v,l,w⟩ := Restart.packed x j 7
  have h0 : Turn.Present x (j-9) 0 (input v) := by
    rw [Turn.Present,Ruler.origin]
    exact Pace.join (l:=9) h.ready.last w (by decide)
  have g := Turn.pathStep h0 8
  rw [Turn.Present] at g
  obtain ⟨a,b,_⟩ := checkWrite ⟨v,l⟩
  have e := (g 0 (Nat.lt_of_lt_of_le (by decide : 0<2) a)).trans b
  rwa [Ruler.frame,show j-9+↑(0:Nat)+↑(8:Nat)=origin n k by unfold j origin;omega] at e

theorem Trace.pair (h : Trace x n (k+1) z p) : Pair x (origin n (k+1)) z p :=
  ⟨h.2.1,h.2.2,h.1.ready.last⟩

theorem Trace.next (h : Trace x n (k+1) z p) :
    Trace (run x 8) n k (run z 8) (p-1) := by
  refine ⟨h.1.next,h.2.1.next,?_⟩
  have f := h.pair.next
  rwa [before] at f

theorem across (d : Nat) (h : Trace x n (d+k) z p) :
    Trace (run x (8*d)) n k (run z (8*d)) (p-↑d) := by
  induction d generalizing x z p with
  | zero =>
    simpa only [Nat.mul_zero,run,Int.natCast_zero,Int.sub_zero,Nat.zero_add] using h
  | succ d ih =>
    rw [show d+1+k=d+k+1 by omega] at h
    rw [show 8*(d+1)=8+8*d by omega,run_add,run_add,show p-↑(d+1)=p-1-↑d by omega]
    exact ih h.next

theorem outer (n k : Nat) :
    Past (chain n k) (Restart.base (extent n (8*k))) := by
  induction k with
  | zero => exact Port.lower false true n
  | succ k ih =>
    have e : Restart.base (extent n (8*k))≤origin n (k+1)-1 := by
      unfold Restart.base origin port center;omega
    have h := ih.underneath e pin 8
    rw [show Restart.base (extent n (8*(k+1)))=
      Restart.base (extent n (8*k))-4*↑(8:Nat) by
      unfold Restart.base extent contact;omega]
    intro i hi
    rw [chain,paint,if_pos (by omega)]
    exact h _ hi

theorem endPoint (n : Nat) : origin n 0=port n-1 := by simp [origin]

theorem finale (h : Shell x n 0) (l : x (origin n 0)=false) :
    Port.Final (run x 69) false true n (x (port n)) := by
  apply Port.docked
  intro i hi
  by_cases u : i<origin n 0
  · exact h i u
  rw [show i=origin n 0 by unfold origin at *;omega,l,dock,
    if_neg (by unfold origin port;omega),
    show (origin n 0-(center n-69)).toNat=136 by unfold origin port;omega]
  decide +kernel

theorem alarm (h : Shell (run x d) n 0) (l : run x d (origin n 0)=false)
    (m : 11*(d+69)+40≤10*n) :
    Outcome x 0 (run x d (port n)) (contact n d+20) := by
  have h0 : Port.Final (run x (d+69)) false true n (run x d (port n)) := by
    rw [run_add]
    exact finale h l
  have g := h0.alarm m
  rw [(Five.fixed _).1] at g
  cases e : run x d (port n) with
  | false =>
    rw [e,Outcome] at g
    rw [Outcome]
    simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_add] at g ⊢
    have f : ∀i,¬detector.fires (run x i) := by
      intro i
      by_cases u : i<contact n d+due false true false false
      · exact g.1 _ (by omega) u
      exact g.2 _ (by omega)
    exact ⟨fun i _ _ => f i,fun i _ => f i⟩
  | true => rw [e] at g;exact g

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Exit
