import Rule30.WatchHeadCanalLaneGrowthGuard

/-! One fixed header location, two genuine input taps. The raw
observer uses the launch age of the two-bit input. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
open Fast (Clock)
open Ruler (frame)

variable (n : Nat) (a b : Bool)

private theorem header (i : Int) (e : root 0 n+43≤i) :
    frame (place n a b) 18 i=place n a b i := by
  let h := high n a b
  let k := (i-root 0 n).toNat
  have s : ¬ k<21 := by unfold k;omega
  rw [show i=root 0 n+↑k by unfold k;omega,h.frame,h,body,body,if_neg s,if_neg s]
  exact railEq (by decide) rfl

def sender : Clock where
  x := place n a b
  d := root 0 n+43
  P := 18
  E := Queue.launch 0 [a,b]
  B := fun j => witness (site n) (root 0 n+43) (18*2^j)
  H := header n a b
  L := witnessAt (bottom n a b) _ 0

theorem loaded : (sender n a b).Loaded program := by
  have e : (List.ofFn fun i : Fin (Fast.raw program).length => rail 17 (44+i.val))=
      Fast.raw program := by decide +kernel
  apply Eq.trans _ e
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  change frame (place n a b) 17 (root 0 n+43+1+↑i.val)=_
  rw [show root 0 n+43+1+↑i.val=root 0 n+↑(44+i.val:Nat) by omega,
    (high n a b).frame,body,if_neg (by omega)]

theorem readAt (i t : Nat) :
    (sender n a b).row t (root 0 n+↑i)=body (18*t) (walk (upper a b) (18*t)) i :=
  (high n a b).frame (18*t) i

private theorem locate (j k : Nat) (l : k<21)
    (p : (walk (upper a b) (18*2^j)).testBit k≠(upper a b).testBit k)
    (e : ∀ i : Fin 21, k<i.val →
      (walk (upper a b) (18*2^j)).testBit i.val=(upper a b).testBit i.val) :
    (sender n a b).tap j=root 0 n+↑k := by
  apply ((sender n a b).change j).unique
  have u : High (sender n a b).x (root 0 n) 0 (upper a b) := high n a b
  constructor
  · rw [readAt,u,body,body,if_pos l,if_pos l]
    exact p
  intro i h
  obtain ⟨v,rfl⟩ : ∃ v : Nat,i=root 0 n+↑v := ⟨(i-root 0 n).toNat,by omega⟩
  rw [readAt,u,body,body]
  by_cases m : v<21
  · rw [if_pos m,if_pos m]
    exact e ⟨v,m⟩ (by dsimp;omega)
  rw [if_neg m,if_neg m]
  exact railEq (by simp) rfl

set_option maxRecDepth 3000
set_option maxHeartbeats 3000000
set_option Elab.async false

theorem address :
    (sender n a b).tap 1=root 0 n+17 ∧ (sender n a b).tap 4=root 0 n+↑(pin a) := by
  refine ⟨locate n a b 1 17 (by decide) ?_ ?_,
    locate n a b 4 (pin a) (by have := pinBounds a;omega) ?_ ?_⟩
  all_goals cases a <;> cases b <;> decide +kernel

def stage (a : Bool) := if a then 385 else 3

set_option exponentiation.threshold 40000 in
private theorem tested : valid (upper a b) ∧
    (column (upper a b) (pin a)).testBit (18*stage a)=b := by
  cases a <;> cases b <;> decide +kernel

theorem letters :
    let c := sender n a b
    c.x (c.tap 1)=a ∧ c.x (c.tap 4)=(!b) ∧ c.row (stage a) (c.tap 4)=b := by
  intro c
  unfold c
  rw [(address n a b).1,(address n a b).2]
  refine ⟨(original n a b).1,(original n a b).2,?_⟩
  have t := tested a b
  rw [readAt,witnessed t.1 (by cases a <;> decide) _ (by have := pinBounds a;omega)]
  exact t.2

theorem seen :
    marked a b ↔ ∃ i, (sender n a b).RawReport (Fast.shape program) 3 i 0 :=
  (sender n a b).rawObserver (p:=goal) (w:=[a,b]) (loaded n a b) rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
