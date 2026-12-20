import Rule30.TrackSpoolSpindleWatchFourRailInput

/-!
Interrupt the stored third ray at ANY of its relay boundaries.
The next count plate reads the changed value and all remaining
instructions use it, up to and including infinite transport.
-/
namespace Rule30.TrackSpool.Spindle.Watch.Four.Rail.Delay
open Ruler (frame)
open StripPlan (Part)
open Third (Triple small hidden crossing meter)
set_option maxRecDepth 8500
set_option maxHeartbeats 9000000

def program (u v : Program) (e : Bool) (n : Nat) := u++(.store n e::v)

theorem launchMark (c : Stage) (u v : Program) (b e : Bool) (n : Nat) :
    let w := program u v e n
    let x := frame (seed c w b) (atTick c u)
    let j := atRay c w u
    x (j-5)=e ∧ Triple (frame x 18) (j-29) (value (input c b) u) e ∧
    Loaded (frame x 18) (j-29) (track n++plates (rest c w v)) := by
  obtain ⟨h,p⟩ := startAfter c u (.store n e::v) b
  have a (l : Nat) := Third.issue h (show StripPlan.Ready _ _
    (Third.plate e::(track n++plates (rest c (program u v e n) v)++[last l])) from p l)
  exact ⟨(a 0).1,(a 0).2.1,fun l => (a l).2.2⟩

theorem visit (c : Stage) (u v : Program) (b e : Bool) (n k : Nat) (l : k≤2*n)
    (eq : value (input c b) u=small e) :
    let w := program u v e n
    let z := frame (seed c w b) (atTick c u+18+9*k)
    let j := atRay c w u-29-↑(16*k:Nat)
    Triple z j (small e) e ∧ Loaded z j (rails (2*n-k)++(meter::plates (rest c w v))) := by
  obtain ⟨_,h,s⟩ := launchMark c u v b e n
  rw [eq] at h
  have a : rails (2*n)=rails k++rails (2*n-k) := by
    unfold rails
    rw [List.replicate_append_replicate,Nat.add_sub_of_le l]
  have g (r : Nat) := s r
  simp only [track,a,List.append_assoc,List.singleton_append,List.cons_append] at g
  dsimp only
  rw [Ruler.add,Ruler.add (seed _ _ _)]
  refine ⟨(hold k h (g 0)).1,?_⟩
  intro r
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using (hold k h (g r)).2

theorem endAt (c : Stage) (u v : Program) (e : Bool) (n k : Nat) (l : k≤2*n) :
    let w := program u v e n
    atRay c w u-29-↑(16*k:Nat)-↑(16*(2*n-k):Nat)-23-↑(width (rest c w v))=dest c w ∧
    atTick c u+18+9*k+(9*(2*n-k)+15+ticks (rest c w v))=9*cycles c w := by
  let w := program u v e n
  have a : aligned c w=u++[.store n e]++rest c w v := by
    simp [aligned,rest,w,program,List.append_assoc]
  have d : width [.store n e]=29+(32*n+23) := by
    change StripPlan.width ((Third.plate e::track n)++[])=_
    rw [List.append_nil,StripPlan.width,track,StripPlan.width_append,length]
    change 29+(16*(2*n)+23)=_
    omega
  dsimp only
  rw [atRay,launch,←(sync c w).2,a,(join _ _).2,(join _ _).1,(join _ _).2,
    (join _ _).1,show ticks [.store n e]=18+(18*n+15) by simp [ticks,Instruction.cost],d,atTick]
  unfold w
  omega

variable {x : Row} {j : Int} {e : Bool} {ps : List Part}

theorem resumed (h : Triple x j (small e) e) (d : Bool) (m : Nat)
    (s : StripPlan.Ready x j (rails m++(meter::ps))) :
    let y := frame (hidden x j d) (9*m+15)
    let r := j-↑(16*m:Nat)-23
    Port y r (state d false) ∧ (crossing y r=true ↔ d=true) ∧ StripPlan.Ready y r ps := by
  have a : StripPlan.Ready (hidden x j d) j (rails m++(meter::ps)) := by
    intro i l
    rw [hidden,HiddenTile.Cascade.set,if_neg (by omega),s i l]
  obtain ⟨p,g⟩ := hold m (Third.patch h d) a
  obtain ⟨t,r⟩ := Third.read p g
  have f := t.port
  rw [(Third.twins e d).2.2.2] at f
  dsimp only
  rw [Ruler.add]
  exact ⟨f,t.test.trans (by cases d <;> decide),r⟩

theorem high (c : Stage) (u v : Program) (b e d : Bool) (n k : Nat) (l : k≤2*n)
    (eq : value (input c b) u=small e) :
    let w := program u v e n
    let z := frame (seed c w b) (atTick c u+18+9*k)
    let j := atRay c w u-29-↑(16*k:Nat)
    let y := hidden z j d
    let t := 9*(2*n-k)+15
    let r := j-↑(16*(2*n-k):Nat)-23
    Port z j 3 ∧ z (j+13)=e ∧ Port y j 3 ∧ y (j+13)=d ∧
    (∀i,i≠j+13 → y i=z i) ∧
    Port (frame y t) r (state d false) ∧
    (crossing (frame y t) r=true ↔ d=true) ∧
    ∀i,Active (frame y (t+ticks (rest c w v)+18*i)) (dest c w-↑(32*i:Nat))
      (value (state d false) v) := by
  obtain ⟨p,g⟩ := visit c u v b e n k l eq
  have a (r : Nat) := g r
  simp only [List.append_assoc,List.cons_append] at a
  have z (r : Nat) := resumed p d (2*n-k) (a r)
  obtain ⟨f,y⟩ := Third.equalPort p
  obtain ⟨i,t⟩ := Third.equalPort (Third.patch p d)
  refine ⟨f,y,i,t,fun r v => by rw [hidden,HiddenTile.Cascade.set,if_neg v],
    (z 0).1,(z 0).2.1,?_⟩
  have h := finish (w:=rest c (program u v e n) v) (z 0).1 (fun r => (z r).2.2)
  have a' : value (state d false) (rest c (program u v e n) v)=value (state d false) v := by
    unfold value rest
    rw [List.foldl_append]
    exact (waits _ _).2
  rw [←Ruler.add,(endAt c u v e n k l).1,a'] at h
  intro r
  rw [Ruler.add]
  exact h.forever r

end Rule30.TrackSpool.Spindle.Watch.Four.Rail.Delay
