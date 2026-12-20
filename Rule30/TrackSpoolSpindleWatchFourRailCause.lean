import Rule30.TrackSpoolSpindleWatchFourRailStart

/-!
At any count instruction the standard port, the generated extra
pair and the rest of the program coexist. The extra high ray alone
can choose a different answer while leaving the full ordinary
port intact. All later instructions consume the changed result.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail
open Ruler (frame)
open StripPlan (Part)
open Third (small hidden crossing)
set_option maxRecDepth 7600
set_option maxHeartbeats 7000000

def rest (c : Stage) (w v : Program) := v++List.replicate (padding c w) Instruction.wait
def atTick (c : Stage) (u : Program) := c.ticks+12+ticks u
def atRay (c : Stage) (w u : Program) := launch c w-↑(width u)

theorem startAfter (c : Stage) (u v : Program) (b : Bool) :
    let w := u++v
    let z := frame (seed c w b) (atTick c u)
    let j := atRay c w u
    Port z j (value (input c b) u) ∧ Loaded z j (plates (rest c w v)) := by
  obtain ⟨_,a,g⟩ := boot c (u++v) b
  rw [aligned,List.append_assoc] at g
  dsimp only
  rw [atTick,Ruler.add]
  exact prefixRun a g

theorem countStart (c : Stage) (u v : Program) (b e : Bool) :
    let w := u++(.count e::v)
    let x := frame (seed c w b) (atTick c u)
    let j := atRay c w u
    x (j-5)=e ∧ Third.Triple (frame x 18) (j-29) (value (input c b) u) e ∧
    Loaded (frame x 18) (j-29) (Third.meter::plates (rest c w v)) := by
  obtain ⟨h,p⟩ := startAfter c u (.count e::v) b
  have g (n : Nat) := Third.issue h (show StripPlan.Ready _ _
      (Third.plate e::Third.meter::(plates (rest c (u++(.count e::v)) v)++[last n])) from p n)
  exact ⟨(g 0).1,(g 0).2.1,fun n => (g n).2.2⟩

theorem countEnd (c : Stage) (u v : Program) (e : Bool) :
    let w := u++(.count e::v)
    atRay c w u-29-23-↑(width (rest c w v))=dest c w ∧
    atTick c u+18+(15+ticks (rest c w v))=9*cycles c w := by
  let w := u++(.count e::v)
  change atRay c w u-29-23-↑(width (rest c w v))=dest c w ∧
    atTick c u+18+(15+ticks (rest c w v))=9*cycles c w
  have z : aligned c w=u++[.count e]++rest c w v := by
    unfold aligned rest
    simp [w,List.append_assoc]
  rw [atRay,launch,←(sync c w).2,z,(join _ _).2,(join _ _).1,(join _ _).2,
    (join _ _).1,show ticks [.count e]=33 by rfl,show width [.count e]=52 by rfl,atTick]
  omega

theorem high (c : Stage) (u v : Program) (b e d : Bool)
    (eq : value (input c b) u=small e) :
    let w := u++(.count e::v)
    let z := frame (seed c w b) (atTick c u+18)
    let j := atRay c w u-29
    let y := hidden z j d
    Port z j 3 ∧ z (j+13)=e ∧ Port y j 3 ∧ y (j+13)=d ∧
    (∀k,k≠j+13 → y k=z k) ∧
    Port (frame y 15) (j-23) (state d false) ∧
    (crossing (frame y 15) (j-23)=true ↔ d=true) ∧
    ∀n,Active (frame y (15+ticks (rest c w v)+18*n)) (dest c w-↑(32*n:Nat))
      (value (state d false) v) := by
  obtain ⟨_,t,g⟩ := countStart c u v b e
  rw [eq] at t
  have k (n : Nat) := Third.control t (g n) d
  obtain ⟨a,f,i,l,p,o,r,_⟩ := k 0
  dsimp only
  rw [Ruler.add]
  refine ⟨a,f,i,l,p,o,r,?_⟩
  have s := finish (w:=rest c (u++(.count e::v)) v) o (fun n => (k n).2.2.2.2.2.2.2)
  have e' := (countEnd c u v e).1
  have f' : value (state d false) (rest c (u++(.count e::v)) v)=value (state d false) v := by
    unfold value rest
    rw [List.foldl_append]
    exact (waits _ _).2
  rw [←Ruler.add,e',f'] at s
  intro n
  rw [Ruler.add]
  exact s.forever n

end Rule30.TrackSpool.Spindle.Watch.Four.Rail
