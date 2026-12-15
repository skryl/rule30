import Rule30.WatchHeadCanalDockSeedCheck

/-! The two 1s are consecutive generations. The first generated
1 is read by an unmarked command, which writes the marked child. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
open Compass.Pulse (Word)
open Fast (Clock)
open Ruler (frame)

def Command (x : Clock) (k n d : Nat) (b : Bool) (v : Word) :=
  let y := x.row n
  let r := 3*k
  x.parse y r (b::v)=true ∧
  x.RawMove (Fast.shape prog) y d ∧
  x.rawWait (Fast.shape prog) y r b v=d ∧
  x.parse (x.row (n+d)) (r+3) (v++production prog r b)=true ∧
  x.E+n=launch r (b::v)

theorem legal {x : Clock} (g : x.Loaded prog) {k n d : Nat} {b : Bool} {v : Word}
    (p : x.E+n=launch (3*k) (b::v)) (f : d=cost prog (3*k) b v) :
    Command x k n d b v := by
  have a : x.E+(n+d)=launch (3*k+3) (v++production prog (3*k) b) := by
    rw [←Nat.add_assoc,p,f]
    exact (Queue.crossed prog (3*k) b v).2
  exact ⟨(x.parsed p _ _).mpr ⟨rfl,rfl⟩,(x.rawMove g p d).mpr f,
    (x.rawDuration g ..).trans f.symm,(x.parsed a _ _).mpr ⟨rfl,rfl⟩,p⟩

theorem program : live.Loaded prog := loaded pair
theorem age10 : live.E=39 := rfl

theorem moves :
    Command live 0 0 385 true [false] ∧
    Command live 1 385 24 false [true] ∧
    Command live 2 409 3136 true [] ∧
    Command live 3 3545 512 true [] := by
  refine ⟨legal program ?_ ?_,legal program ?_ ?_,legal program ?_ ?_,legal program ?_ ?_⟩
  all_goals try rw [age10]
  all_goals decide +kernel

theorem route : Age.Run prog live 0 3 3545 := by
  obtain ⟨x,y,z,_⟩ := moves
  exact .step (.inr ⟨program,x.2.1⟩) (.step (.inr ⟨program,y.2.1⟩)
    (.step (.inr ⟨program,z.2.1⟩) (.ready _)))

theorem fourth : Age.Run prog live 0 4 4057 := by
  obtain ⟨x,y,z,t⟩ := moves
  exact .step (.inr ⟨program,x.2.1⟩) (.step (.inr ⟨program,y.2.1⟩)
    (.step (.inr ⟨program,z.2.1⟩) (.step (.inr ⟨program,t.2.1⟩) (.ready _))))

theorem generation :
    let s := source pair
    (CTS.next s).tape=[false,true] ∧
    (iterateSource CTS.next s 2).tape=[true] ∧
    (iterateSource CTS.next s 2).phase.val=0 ∧
    prog.rules (iterateSource CTS.next s 2).phase=[true] ∧
    (iterateSource CTS.next s 3).tape=[true] ∧
    goal.marked (iterateSource CTS.next s 3) ∧
    (∀ i<3, ¬goal.marked (iterateSource CTS.next s i)) ∧
    CTS.halted (iterateSource CTS.next s 4) := by
  intro s
  refine ⟨?_,?_,?_,?_,?_,⟨?_,?_⟩,?_,?_⟩
  all_goals first | (unfold s;decide +kernel) | (unfold s CTS.halted;decide +kernel) | skip
  intro i h
  unfold s
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> unfold Plan.Target.marked <;> decide +kernel

theorem marked10 : marked pair := ⟨3,generation.2.2.2.2.2.1⟩

theorem current :
    live.State (iterateSource CTS.next (source pair) 3) 3545 ∧
    live.Mark 2 1 (live.row 3545) ∧
    live.State (iterateSource CTS.next (source pair) 4) 4057 := by
  have a := live.start (p:=prog) (w:=pair) rfl
  have h := route.endState a
  exact ⟨h,(live.mark (p:=goal) h).mp generation.2.2.2.2.2.1,fourth.endState a⟩

private theorem read (n j : Nat) {t : Nat} {i : Int} {b : Bool}
    (e : live.P*n=t) (h : live.tap j+↑t=i) (l : run live.x t i=b) :
    live.row n (live.tap j)=b := by
  rw [Clock.row,frame,e,h,l]

theorem taps :
    live.row 0 (live.tap 1)=false ∧
    live.row 385 (live.tap 4)=true ∧
    live.row 409 (live.tap 7)=false ∧
    live.row 3545 (live.tap 10)=false := by
  obtain ⟨a,b,c,d⟩ := pins
  obtain ⟨u,v,w,z⟩ := levels
  exact ⟨read _ _ rfl (by rw [a];decide +kernel) u,read _ _ rfl (by rw [b];decide +kernel) v,
    read _ _ rfl (by rw [c];decide +kernel) w,read _ _ rfl (by rw [d];decide +kernel) z⟩

theorem parent :
    live.tap 7+↑(live.P*409:Nat)=32 ∧ live.tap 10+↑(live.P*3545:Nat)=0 ∧
    (∀ i<7090, ¬detector.fires (run live.x i)) ∧
    detector.fires (run live.x 7090) ∧ run live.x 7090 0=false ∧
    suppressed (flip (run live.x 818) (live.tap 7+↑(live.P*409:Nat))) 6272 := by
  obtain ⟨_,_,c,d⟩ := pins
  have h : live.tap 7+↑(live.P*409:Nat)=32 := by rw [c];decide +kernel
  rw [h]
  exact ⟨rfl,by rw [d];decide +kernel,arrival10.1,arrival10.2.1,arrival10.2.2,removeParent⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
