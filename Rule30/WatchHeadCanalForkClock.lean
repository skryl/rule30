import Rule30.WatchHeadCanalForkBoard

/-! A common two-tick moving clock. The site addresses and
the raw header location do not vary with either input bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
open Fast (Clock Top)
open Ruler (frame)
open Dock.Seed (prog goal source marked)
open Watched.Control.Motion.Vault (Ray.walk)

variable (n : Nat) (a b : Bool)

def sender : Clock where
  x := board n a b
  d := root n+25
  P := 2
  E := launch 0 [a,b]
  B := fun j => witness (base n) (root n+25) (2^(1+j))
  H := (exposed n a b).returns (k:=25) (by cases a <;> cases b <;> decide +kernel)
  L := by
    intro j
    have h := (low n a b).changed (root n+25) (1+j)
    rw [Nat.pow_add] at h ⊢
    exact h

theorem loaded : (sender n a b).Loaded prog := by
  have p : (List.ofFn fun i : Fin (Fast.raw prog).length =>
      (Ray.walk (raw a b) 1).testBit (26+i.val))=Fast.raw prog := by
    cases a <;> cases b <;> decide +kernel
  apply Eq.trans _ p
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  rw [←(exposed n a b).run 1 (26+i.val)]
  change frame (board n a b) 1 (root n+25+1+↑i.val)=_
  apply congrArg (frame (board n a b) 1)
  omega

theorem observed :
    Dock.Seed.marked [a,b] ↔ ∃ i, (sender n a b).RawReport (Fast.shape prog) 1 i 0 :=
  (sender n a b).rawObserver (p:=goal) (w:=[a,b]) (loaded n a b) rfl

private theorem locate (r j : Nat)
    (p : Ray.walk (raw a b >>> j) (2*2^r)=(raw a b >>> j) ^^^ 1) :
    (sender n a b).tap r=root n+↑j := by
  have h : Top (sender n a b).x (root n) (raw a b) := exposed n a b
  exact (sender n a b).locate (h.higher j) r p

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem address :
    (sender n a b).tap 1=root n+22 ∧ (sender n a b).tap 4=root n+17 := by
  refine ⟨locate n a b 1 22 ?_,locate n a b 4 17 ?_⟩
  all_goals cases a <;> cases b <;> decide +kernel

theorem later :
    (sender n true false).tap 7=root n+7 ∧ (sender n true false).tap 10=root n := by
  refine ⟨locate n true false 7 7 (by decide +kernel),?_⟩
  simpa using locate n true false 10 0 (by decide +kernel)

def first (a : Bool) := if a then 385 else 3

theorem readAt (j t : Nat) :
    (sender n a b).row t (root n+↑j)=(Ray.walk (raw a b) (2*t)).testBit j :=
  (exposed n a b).run (2*t) j

theorem letters :
    let c := sender n a b
    c.x (c.tap 1)=a ∧ c.x (c.tap 4)=b ∧ c.row (first a) (c.tap 4)=b := by
  intro c
  unfold c
  rw [(address n a b).1,(address n a b).2]
  refine ⟨(inputs n a b).1,(inputs n a b).2,?_⟩
  rw [show (17:Int)=↑(17:Nat) from rfl,readAt]
  cases a <;> cases b <;> decide +kernel

theorem generation :
    let c := sender n true false
    c.row 385 (c.tap 4)=false ∧ c.row 385 (c.tap 7)=true ∧
    c.row 409 (c.tap 7)=true ∧ c.row 3545 (c.tap 10)=true := by
  intro c
  unfold c
  refine ⟨(letters n true false).2.2,?_⟩
  rw [(later n).1,(later n).2,show (7:Int)=↑(7:Nat) from rfl,readAt,readAt]
  have p := readAt n true false 0 3545
  rw [Int.natCast_zero,Int.add_zero] at p
  rw [p]
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
