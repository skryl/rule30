import Rule30.DoubleRelayScalePath

/-!
Equal unbounded amounts at the intervention, one shared DECJZ X,
then a copy versus a doubling. The terminal register sums and the
numbers of executed source instructions differ.
-/
namespace Rule30.Two.RelayScale
open Choice (board center)
open Choice.Index (tag)
open Feedback.Wall

def doneState (q : Nat) (u : Bool) : Config PC :=
  if u then ⟨.sink,4*q+2,0⟩ else ⟨.stop,0,2*q+1⟩

theorem decisive (x y q : Nat) (g f : Bool) (p : 0<q) (h : max x y=min x y+2*q+1)
    (b : Nat) (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let k := min x y+q
    let z := fork x y g k f
    let u := decide (y<x) ^^ f
    let t := 516+1040*q
    let c := center (2*q+1) (padding x y)
    let last := 516+1040*(3*q+1)+8
    current z b=some ⟨.pay u,q,q⟩ ∧ View ⟨.pay u,q,q⟩ z ∧
    current (run z (t+4)) b=some (branch (2*q) u) ∧
    View (branch (2*q) u) (run z (t+4)) ∧
    run z (t+4) (c+72)=decide ((branch (2*q) u).x=0) ∧
    current (run z (t+524)) b=some (if u then ⟨.twice,0,2*q⟩ else ⟨.copy,2*q,0⟩) ∧
    current (run z (t+525)) b=(if u then some ⟨.again,1,2*q⟩ else none) ∧
    current (run z last) b=some (doneState q u) ∧ View (doneState q u) (run z last) ∧
    (detector.eventually z ↔ u=false) := by
  let u := decide (y<x) ^^ f
  obtain ⟨a,v,_,r,w⟩ := path x y q g f p h b hb
  obtain ⟨s,launch,atStart,here⟩ := r q (by omega)
  have hh : course q q=Task.send 0 (2*q) := by simp [course];omega
  rw [hh,show 3*q+1-q=2*q+1 by omega] at launch
  rw [show 3*q+1-q=2*q+1 by omega] at atStart
  rw [hh] at here
  obtain ⟨s',endLaunch,atEnd,last⟩ := r (3*q+1) (by omega)
  have he : course q (3*q+1)=Task.scale 0 (2*q) := by
    rw [course,if_neg (by omega),Nat.sub_self,show 3*q+1-q-1=2*q by omega]
  rw [he,Nat.sub_self] at endLaunch
  rw [Nat.sub_self] at atEnd
  rw [he] at last
  change Ready _ _ _ u _ at launch endLaunch
  have e : (Task.scale 0 (2*q)).finish u=doneState q u := by
    cases u <;> simp [Task.finish,Task.raw,Ferry.Job.credit,doneState] <;> omega
  dsimp only
  refine ⟨a,v,here 4 (by decide) (by omega),?_,?_,?_,?_,?_,?_,?_⟩
  · rw [run_add,atStart];exact View.branch launch
  · rw [run_add,atStart,(taps launch).2.2]
    change u=decide ((branch (2*q) u).x=0)
    cases u <;> simp [branch]
  · rw [here 524 (by decide) (by omega)]
    change checkpoint _ u _=some (if u then _ else _)
    cases u <;> rfl
  · rw [here 525 (by decide) (by omega)]
    change checkpoint _ u _=(if u then _ else _)
    cases u <;> rfl
  · rw [last 8 (by decide) (by omega)]
    exact congrArg some e
  · rw [run_add,atEnd,show doneState q (decide (y<x) ^^ f)=(Task.scale 0 (2*q)).finish u from e.symm]
    exact done endLaunch
  constructor
  · rintro ⟨t,l⟩;exact ((w t).mp l).2
  intro l
  have hh : 1040*(min x y+q)+524≤13*extent x y+4 := by
    have size := duration x y
    have margin : 1040*slots x y+8+64≤6*extent x y := Ferry.room _ _
    omega
  exact ⟨13*extent x y+4-(1040*(min x y+q)+524),(w _).mpr ⟨by omega,l⟩⟩


def active (s : Config PC) := s.pc≠.stop ∧ s.pc≠.sink

def follows : Nat → Config PC → Config PC → Prop
  | 0,s,u => s=u
  | n+1,s,u => active s ∧ follows n (Two.step program s) u

theorem follows.exact {n : Nat} {s u : Config PC} (h : follows n s u) :
    iterateSource (Two.step program) s n=u ∧
    ∀ j<n, active (iterateSource (Two.step program) s j) := by
  induction n generalizing s with
  | zero => exact ⟨h,by omega⟩
  | succ n ih =>
    obtain ⟨a,b⟩ := ih h.2
    refine ⟨a,?_⟩
    intro j l
    cases j with
    | zero => exact h.1
    | succ j => exact b j (by omega)

private theorem copied (r x : Nat) :
    follows (2*r+1) ⟨.takeX,r,x⟩ ⟨.stop,0,x+r⟩ := by
  induction r generalizing x with
  | zero => exact ⟨by constructor <;> intro h <;> contradiction,rfl⟩
  | succ r ih =>
    rw [show 2*(r+1)+1=2*r+1+1+1 by omega,show x+(r+1)=x+1+r by omega]
    exact ⟨by constructor <;> intro h <;> contradiction,by constructor <;> intro h <;> contradiction,ih (x+1)⟩

private theorem doubledAll (r x : Nat) :
    follows (3*r+1) ⟨.takeY,x,r⟩ ⟨.sink,x+2*r,0⟩ := by
  induction r generalizing x with
  | zero => exact ⟨by constructor <;> intro h <;> contradiction,rfl⟩
  | succ r ih =>
    rw [show 3*(r+1)+1=3*r+1+1+1+1 by omega,show x+2*(r+1)=x+2+2*r by omega]
    exact ⟨by constructor <;> intro h <;> contradiction,by constructor <;> intro h <;> contradiction,by constructor <;> intro h <;> contradiction,ih (x+2)⟩

def length (q : Nat) (u : Bool) := if u then 3*(2*q+1)+2 else 2*(2*q+1)+1

/-- The same DECJZ X instruction launches 2D+1 steps on the copy
path and 3D+2 on the doubling path before the first stop or sink. -/
theorem count (q : Nat) (u : Bool) :
    iterateSource (Two.step program) (branch (2*q) u) (length q u)=doneState q u ∧
    ∀ j<length q u, active (iterateSource (Two.step program) (branch (2*q) u) j) := by
  apply follows.exact
  cases u
  · rw [length,if_neg (by decide),show 2*(2*q+1)+1=2*(2*q)+1+1+1 by omega]
    have p := copied (2*q) 1
    rw [show 1+2*q=2*q+1 by omega] at p
    exact ⟨by constructor <;> intro h <;> contradiction,by constructor <;> intro h <;> contradiction,p⟩
  have p := doubledAll (2*q+1) 0
  rw [show 0+2*(2*q+1)=4*q+2 by omega] at p
  exact ⟨by constructor <;> intro h <;> contradiction,p⟩


/-- A diagnostic reversal of the later X-zero wire alone preserves
the decoded configuration at that tick, returns a legal packet for
the other arithmetic path after 1036 ticks, and reverses the eventual
fixed detector outcome. -/
theorem zeroResponse {r : Row} {q d s k : Nat} {g : Bool}
    (a : Ready r (q+1) (.send 0 q) g d) (v : Ferry.Valid s k (Task.send 0 q).raw)
    (e : Bool) :
    let z := flip r q d e
    inspect z (center (q+1) d) s k 4=some (branch q g) ∧
    View ((Task.scale q 0).source (g ^^ e)) (run z 1036) ∧
    (∀ t, detector.fires (run z t) ↔ 4+t=Choice.time (q+1) d ∧ (g ^^ e)=false) := by
  obtain ⟨l,m,p,u⟩ := test a e
  rw [show decide ((branch q g).x=0)=g by cases g <;> simp [branch]] at m
  rw [m] at p u
  dsimp only
  refine ⟨?_,u,?_⟩
  · have w : flip r q d e (center (q+1) d-12)=false := by
      have h : run (board r (q+1) d) 4 (center (q+1) d-12)=false := (taps a).1
      cases e <;> simp [flip,Recurrent.toggle,if_neg (show center (q+1) d-12≠center (q+1) d+72 by omega),h]
    have h : Ferry.Valid s (k+1) (Task.scale q 0).raw := by
      have b := v.step (by rw [← a.exactSize];omega)
      rw [Task.lower _ (by rw [← a.exactSize];omega)] at b
      exact b
    have b := p.readJob h 0 (by decide)
    rw [run] at b
    have y : future (flip r q d e) (center (q+1) d) s k 4=.scale q 0 := by
      rw [future,show 1040-4=1036 by decide,flip_resume,
        show center (q+1) d-480=center q d by unfold center Choice.distance;omega,b,Task.recover]
    simp [inspect,w,l,y,before]
  intro t
  by_cases h : t<1036
  · apply iff_of_false _ (by rw [Choice.later];omega)
    intro hit
    apply a.early (t:=4+t) (by omega)
    rw [run_add]
    intro i
    have l : detector.start+i.val≤72 := by
      have := i.isLt
      change i.val<(List.ofFn (fun j : Fin 137 => pattern.testBit j.val)).length at this
      rw [List.length_ofFn] at this
      change -64+(i.val:Int)≤72;omega
    have big : 1040≤center (q+1) d := by
      have b := a.space.room
      rw [Ferry.size] at b
      unfold center Choice.distance
      omega
    refine Eq.trans ?_ (hit i)
    apply light_cone
    intro j _ hi
    cases e
    · rfl
    simp only [flip,if_true,Recurrent.toggle,if_neg (show j≠center (q+1) d+72 by omega)]
  rw [show t=1036+(t-1036) by omega,run_add,flip_resume,p.alarm,Choice.later]
  exact and_congr (by omega) Iff.rfl

end Rule30.Two.RelayScale
