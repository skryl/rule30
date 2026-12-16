import Rule30.ForwardLoomBraidDuplexProbe
import Rule30.ForwardLoomBraidScanFoldTail

/-! Both complete Rule 110 generations on a single Rule 30 orbit.
Copy each five-cell source neighborhood in center-out order. The
two fixed taps at a common site are seven ticks apart. -/
namespace Rule30.ForwardLoom.Braid.Duplex.Fold
open Scan (step110 rule110)
open Scan.Fold (center slot center_slot Tails)

def source (v : Row) (k : Nat) := v (center (k/5)-2+↑(k%5))
def readSite (s : Nat) : Int := -45*↑s-28
def Emits (x v : Row) (s : Nat) :=
  (!run x (60*s+50) (readSite s))=step110 v (center s) ∧
  (!run x (60*s+57) (readSite s))=step110 (step110 v) (center s)

variable {v x : Row} {n p s : Nat}

theorem five (v : Row) (s i : Nat) (a : i<5) :
    source v (5*s+i)=v (center s-2+↑i) := by
  rw [source,show (5*s+i)/5=s by omega,show (5*s+i)%5=i by omega]

theorem fits (v : Row) (s : Nat) :
    twice (source v (5*s)) (source v (5*s+1)) (source v (5*s+2))
      (source v (5*s+3)) (source v (5*s+4)) =
    step110 (step110 v) (center s) := by
  have z := five v s 0 (by decide)
  simp only [Nat.add_zero,Int.natCast_zero,Int.add_zero] at z
  rw [z,five v s 1 (by decide),five v s 2 (by decide),
      five v s 3 (by decide),five v s 4 (by decide)]
  unfold twice step110
  congr 3 <;> omega

theorem finite (h : Contains x (source v) n) (l : 5*s+5≤n) : Emits x v s := by
  constructor
  · rw [show 60*s+50=12*(5*s+1)+38 by omega,
        show readSite s=site (5*s+1)-19 by unfold readSite site;omega,
        finiteFirst h (by omega),Bool.not_not,
        show 5*s+1+1=5*s+2 by omega,show 5*s+1+2=5*s+3 by omega,
        five v s 1 (by decide),five v s 2 (by decide),five v s 3 (by decide),step110]
    congr 2 <;> omega
  rw [show 60*s+57=12*(5*s)+57 by omega,
      show readSite s=site (5*s)-28 by unfold readSite site;omega,
      finiteSecond h l,Bool.not_not,fits]

theorem serial (v e : Row) (s : Nat) : Emits (board (source v) e) v s := by
  apply finite (n:=5*s+5) _ (Nat.le_refl _)
  intro j l u
  rw [patch,if_neg (by omega),board,board]
  simp [u]

theorem whole (v e : Row) (j : Int) :
    (!run (board (source v) e) (60*slot j+50) (readSite (slot j)))=step110 v j ∧
    (!run (board (source v) e) (60*slot j+57) (readSite (slot j)))=step110 (step110 v) j := by
  simpa only [Emits,center_slot] using serial v e (slot j)

theorem copied (h : Tails v n p) (k : Nat) (l : 10*(n+2)≤k) :
    source v (k+10*p)=source v k := by
  rw [source,source,center,center]
  by_cases b : k/5%2=0
  · rw [if_pos (by omega),if_pos b]
    exact (congrArg v (show (↑((k+10*p)/5/2:Nat):Int)-2+↑((k+10*p)%5) =
      ↑(k/5/2:Nat)-2+↑(k%5)+↑p by omega)).trans (h.2.1 _ (by omega))
  rw [if_neg (by omega),if_neg b]
  exact (congrArg v (show -(↑((k+10*p)/5/2:Nat):Int)-1-2+↑((k+10*p)%5) =
    -↑(k/5/2:Nat)-1-2+↑(k%5)-↑p by omega)).trans (h.2.2 _ (by omega))

theorem install (h : Tails v n p) :
    ∃ (x : Row) (u r : Nat), 0<r ∧
      (∀ j : Int, j≤ -1-↑u → x (j-r)=x j) ∧
      (∀ j : Int, 15≤j → x j=false) ∧
      ∀ s, Emits x v s := by
  have q : Periodic (source v) (10*(n+2)) (10*p) := ⟨by have := h.1;omega,copied h⟩
  obtain ⟨u,r,a,_,b⟩ := q.west
  refine ⟨board (source v) (fun _ => false),u,r,a,b _,?_,serial v _⟩
  intro j l
  rw [board,if_neg (by omega),if_neg (by omega)]

end Rule30.ForwardLoom.Braid.Duplex.Fold
