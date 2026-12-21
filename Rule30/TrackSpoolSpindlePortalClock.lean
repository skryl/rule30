import Rule30.TrackSpoolSpindlePortalRun
import Rule30.WatchHeadPilot

/-!
Use the alternating trits to run any register to the west of a
checkerboard. Equality holds on every strictly lower ray through
the actual conversion time, independent of the input count.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

def live (x : Tape) (n t : Nat) (j : Int) :=
  Ruler.frame (RingScan.row x) t (j-↑(n+31:Nat))
def drive (y : Row) (n : Nat) :=
  Ruler.frame y n 0=decide (n%2=0) ∧ (Ruler.frame y n 0 || Ruler.frame y n 1)=true

structure Active (x : Tape) (n i : Nat) (b : Bool) : Prop where
  room : 2≤n
  panel : Window x n 32 (seed false).testBit
  source : Primed x n pulse (15*i) (Turn.lead b)

variable {x : Tape} {n i t : Nat} {a b : Bool} {y : Row}

theorem site (x : Tape) (t n : Nat) (j : Int) :
    live x n t j=Rule30.run (RingScan.row x) t (↑t-↑(n+31:Nat)+j) := by
  rw [live,Ruler.frame];congr 1;omega

theorem pin (x : Tape) (t n k : Nat) :
    live x n t (-↑k)=steps x t (n+31+k) := by
  rw [site,←run_eq,atTime,Cascade.frame]
  congr 1;omega

theorem pair (x : Tape) (n t : Nat) :
    live x n t 0=(trit x (n+32) t).bit ∧
    (live x n t 0 || live x n t 1)=(trit x (n+32) t).opened := by
  have e : live x n t 1=steps x t (n+30) := by
    rw [site,←run_eq,atTime,Cascade.frame]
    congr 1;omega
  rw [e,show live x n t 0=steps x t (n+31) from pin x t n 0,trit]
  change steps x t (n+30+1)=(state _ (n+30+2)).bit ∧
    (_ || _)=(state _ (n+30+2)).opened
  rw [Growth.decode]
  cases steps x t (n+30) <;> cases steps x t (n+30+1) <;> decide

theorem liveStep (x : Tape) (n t : Nat) (j : Int) :
    live x n (t+1) j=localRule (live x n t j) (live x n t (j+1)) (live x n t (j+2)) := by
  unfold live
  rw [HeadPilot.tick]
  congr 2 <;> omega

theorem Active.idle (g : Active x n i b) (l : t<date i) :
    live x n t 0=decide (t%2=0) ∧ (live x n t 0 || live x n t 1)=true := by
  have z := pair x n t
  rw [(report g.room g.panel g.source).1 _ l] at z
  by_cases e : t%2=1
  · rw [decide_eq_false (by omega)]
    rw [wave,show phase false t=true by simp [phase,e]] at z
    exact z
  rw [decide_eq_true (by omega)]
  rw [wave,show phase false t=false by simp [phase,e]] at z
  exact z

theorem Active.arrived (g : Active x n i b) :
    live x n (date i) 0=phase false i ∧
    (live x n (date i) 0 || live x n (date i) 1)=phase false i := by
  have z := pair x n (date i)
  rw [(report g.room g.panel g.source).2.1] at z
  cases e : phase false i <;> rw [e] at z <;> exact z

theorem Active.before (g : Active x n i b)
    (r : ∀j,j<0 → live x n 0 j=y j) (d : ∀t,drive y t) (l : t≤date i) :
    ∀j,j<0 → live x n t j=Ruler.frame y t j := by
  induction t with
  | zero => rwa [Ruler.origin]
  | succ t ih =>
    have a := g.idle l
    have c := d t
    intro j e
    rw [liveStep,HeadPilot.tick,ih (by omega) j e]
    by_cases u : j= -1
    · rw [u,show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,localRule,localRule,
        a.2,c.2]
    rw [ih (by omega) _ (by omega)]
    by_cases v : j= -2
    · rw [v,show (-2:Int)+2=0 by decide,a.1,c.1]
    rw [ih (by omega) _ (by omega)]

theorem flatDrive {t : Nat} (l : t%2=0) (s : Nat) : drive (Ruler.frame HeadPilot.flat t) s := by
  unfold drive
  rw [←Ruler.add,HeadPilot.alternating _ _ (by omega),HeadPilot.alternating _ _ (by omega),
    Bool.or_eq_true]
  rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff]
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
