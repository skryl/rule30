import Rule30.TagRelayApexSpare
import Rule30.TagRelayApexGuardian
import Rule30.TagRelayApexBridgeFaultDual

/-! In-flight blanking still restores the entire command and western continuation if the table treats a blanked flag and a sound flag alike. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

open HiddenTile
open HiddenTile.Holly.Home.Four (Store)
open Fir (view)
open Guardian (Mode)
open Bridge (compile output script)
namespace Repeater.Spare
open Clear (live)
open Rule30.TagRelay.Sixteen.Switch (Table)
set_option maxRecDepth 6000
set_option maxHeartbeats 1300000
variable {x y : Row} {n k : Nat} {i : Nibble} {f : Feed} {m : Mask} {r : Active}

variable {t : Nat}

def flight (x : Row) (a : Mode) (t : Nat) :=
  if t<2066 then run x t else run (Guardian.clear a (run x 2066)) (t-2066)

theorem pass (x : Row) : flight x .pass=run x := by
  funext j
  rw [flight]
  split
  · rfl
  rw [show Guardian.clear .pass=fun y => y by funext y v;simp [Guardian.clear],
    ←run_add,Nat.add_sub_of_le (by omega)]

theorem nick (x : Row) : flight x .nick=Loss.trial x := by
  funext j
  rw [flight,Guardian.nick,Loss.trial]

theorem blank (x : Row) : flight x .blank=Loss.Blank.trial x := by
  funext j
  rw [flight,Guardian.blank,Loss.Blank.trial]

theorem tail (x : Row) (a : Mode) (u : 2066≤t) (k : Nat) :
    flight x a (t+k)=run (flight x a t) k := by
  simp only [flight,if_neg (by omega : ¬t+k<2066),if_neg (by omega : ¬t<2066),
    ←run_add,show t+k-2066=t-2066+k by omega]

def heard (a : Mode) (i : Nibble) := if a=.blank ∧ i=5 then (6:Nibble) else i

theorem crossed (g : Ready x (Cross.issue n y) i) (l : 148≤n) (a : Mode) :
    Store (view (run (Guardian.clear a (run x 2066)) (1515+10*n)) (↑n-1229)) y
      (Cross.arrive (heard a i)) := by
  cases a
  · rw [show Guardian.clear .pass=fun z => z by funext z j;simp [Guardian.clear],
      ←run_add,show 2066+(1515+10*n)=3581+10*n by omega,heard,if_neg (by simp)]
    exact Cross.arrived g l
  · rw [Guardian.nick,heard,if_neg (by simp)]
    exact Bridge.Fault.Dual.cross g l
  rw [Guardian.blank]
  by_cases h : i=5
  · subst i
    have d := Loss.Blank.receive (r:=Cross.reader) (y:=Cross.supply y) g l
      Cross.aligned Cross.quiet (Cross.recognized 6)
    rw [Loss.flight,show Cross.reader.width=1518 from rfl,
      show Cross.reader.ticks=1249 from rfl,show 96+10*n+1249=1345+10*n by omega,
      show (n:Int)-881-↑(1518:Nat)+↑(1249:Nat)=↑n-1150 by omega] at d
    have w := Cross.landed d.1 d.2
    have e : view (run (view (run (Loss.Blank.erase x) (1345+10*n)) (↑n-1150)) 170) (-79)=
        view (run (Loss.Blank.erase x) (1515+10*n)) (↑n-1229) := by
      funext j
      rw [Fir.view_run,←run_add,view,view,view]
      congr 1 <;> omega
    rw [e] at w
    exact w
  rw [Loss.Blank.unchanged (r:=Cross.reader) (n:=n) (y:=Cross.supply y) g l h,←run_add,
    show 2066+(1515+10*n)=3581+10*n by omega,heard,if_neg (by simp [h])]
  exact Cross.arrived g l

theorem entry (F : Table) (z : F 6=F 5) (g : Ready x ((compile F).tape y) i) (a : Mode) :
    Store (view (flight x a 541235) 170) (Lift.supply y) (output (F i)) := by
  let s := script F
  have q : Bridge.gap s=43639 := by
    rw [Bridge.gap,show Sixteen.Switch.distance s=42240 from
      (Sixteen.Switch.geometry (Bridge.target F)).2]
  have c := crossed (n:=Bridge.gap s)
    (y:=Sixteen.Switch.issue s (Lift.supply y)) g (by omega) a
  have b := Sixteen.Switch.action (Bridge.target F) c
  have e : view (run (view (run (Guardian.clear a (run x 2066)) (1515+10*Bridge.gap s))
      (↑(Bridge.gap s)-1229)) 101264) (-42240)=view (flight x a 541235) 170 := by
    funext j
    rw [flight,if_neg (by decide),q,Fir.view_run,←run_add,view,view,view]
    rw [show (1515+10*43639+101264:Nat)=541235-2066 by decide,
      show (↑(43639:Nat):Int)-1229+(-42240+j)=170+j by omega]
  have u : F (heard a i)=F i := by
    rw [heard]
    split
    · rename_i h;rw [h.2,z]
    rfl
  rwa [e,Bridge.target,Bridge.before,u] at b

end Repeater.Spare


end Rule30.TagRelay.Apex
