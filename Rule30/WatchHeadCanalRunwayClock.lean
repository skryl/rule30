import Rule30.WatchHeadCanalRunwayStart

/-! The actual moving clock and the four live head addresses.
The first two symbols occupy literal sites at time zero. Physical
polarity at later launches is recorded separately. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Fast (Top Clock)
open Compass.Pulse (Word)
open Ruler (frame)
open Dock.Seed (prog goal)
open Watched.Control.Motion.Vault (Ray.walk)

variable (n : Nat) (w : Word)

theorem upper : Top (place n w) (root n) (bits w) := exposed n initial w

private theorem returns : Ray.walk (bits w) 2 >>> 35=bits w >>> 35 := by
  match w with
  | [] => decide +kernel
  | [a] => cases a <;> decide +kernel
  | a::b::_ => rw [bits];cases a <;> cases b <;> decide +kernel

def sender : Clock where
  x := place n w
  d := root n+35
  P := 2
  E := launch 0 w
  B := fun j => witness (site n) (root n+35) (2^(1+j))
  H := (upper n w).returns (k:=35) (returns w)
  L := by
    intro j
    have h := (bottom n initial w).changed (root n+35) (1+j)
    rw [Nat.pow_add] at h ⊢
    exact h

theorem loaded : (sender n w).Loaded prog := by
  have p : (List.ofFn fun i : Fin (Fast.raw prog).length =>
      (Ray.walk (bits w) 1).testBit (36+i.val))=Fast.raw prog := by
    match w with
    | [] => decide +kernel
    | [a] => cases a <;> decide +kernel
    | a::b::_ => rw [bits];cases a <;> cases b <;> decide +kernel
  apply Eq.trans _ p
  unfold Clock.table
  apply congrArg List.ofFn
  funext i
  rw [←(upper n w).run 1 (36+i.val)]
  change frame (place n w) 1 (root n+35+1+↑i.val)=_
  apply congrArg (frame (place n w) 1)
  omega

theorem observed : Dock.Seed.marked w ↔ ∃ i, (sender n w).RawReport (Fast.shape prog) 1 i 0 :=
  (sender n w).rawObserver (p:=goal) (w:=w) (loaded n w) rfl

theorem age : (sender n w).E=launch 0 w := rfl
theorem rate : (sender n w).P=2 := rfl
theorem actual : (sender n w).x=place n w := rfl

theorem locate (r j : Nat)
    (p : Ray.walk (bits w >>> j) (2*2^r)=(bits w >>> j) ^^^ 1) :
    (sender n w).tap r=root n+↑j := by
  have h : Top (sender n w).x (root n) (bits w) := upper n w
  exact (sender n w).locate (h.higher j) r p

theorem readAt (j t : Nat) :
    (sender n w).row t (root n+↑j)=(Ray.walk (bits w) (2*t)).testBit j :=
  (upper n w).run (2*t) j

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

variable (a b : Bool)

theorem singleton :
    (sender n [a]).tap 1=root n+32 ∧ (sender n [a]).tap 4=root n+↑(pin a) ∧
    (sender n [a]).x ((sender n [a]).tap 1)=a := by
  have h := locate n [a] 1 32 (by cases a <;> decide +kernel)
  refine ⟨h,locate n [a] 4 (pin a) (by cases a <;> decide +kernel),?_⟩
  rw [actual,h,upper]
  cases a <;> decide +kernel

theorem pair :
    let c := sender n [a,b]
    c.tap 1=root n+32 ∧ c.tap 4=root n+↑(pin a) ∧
      c.x (c.tap 1)=a ∧ c.x (c.tap 4)=b := by
  have h := locate n [a,b] 1 32 (by cases a <;> cases b <;> decide +kernel)
  have q := locate n [a,b] 4 (pin a) (by cases a <;> cases b <;> decide +kernel)
  refine ⟨h,q,?_⟩
  rw [actual,h,q,upper,upper]
  cases a <;> cases b <;> decide +kernel

def child (b : Bool) := if b then 5 else 8
def finalStep (b : Bool) := if b then 3529 else 3545

theorem later :
    let c := sender n [true,b]
    c.tap 7=root n+18 ∧ c.tap 10=root n+↑(child b) := by
  refine ⟨locate n [true,b] 7 18 ?_,locate n [true,b] 10 (child b) ?_⟩
  all_goals cases b <;> decide +kernel

theorem levels :
    let c := sender n [true,b]
    c.row 385 (c.tap 4)=(!b) ∧ c.row 385 (c.tap 7)=true ∧
    c.row (385+Fork.second b) (c.tap 7)=false ∧
    c.row (finalStep b) (c.tap 10)=b := by
  intro c
  unfold c
  rw [(pair n true b).2.1,(later n b).1,(later n b).2,show (18:Int)=↑(18:Nat) from rfl,
    readAt,readAt,readAt,readAt]
  cases b <;> decide +kernel

theorem firstLevel :
    (sender n [true]).row 49 ((sender n [true]).tap 4)=true ∧
    (sender n [false,true]).row 3 ((sender n [false,true]).tap 4)=true := by
  rw [(singleton n true).2.1,(pair n false true).2.1,readAt,readAt]
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
