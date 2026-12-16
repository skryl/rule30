import Rule30.TrackChimeVanePlate

namespace Rule30.TrackChime.Vane
open Rule30.TagRelay Rule30.TagRelay.Apex
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly.Home.Sixteen (Nibble Ready code span)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
open Rule30.Packet (Has evolve)
set_option Elab.async false
set_option maxHeartbeats 2500000
open Rule30.Plan.Packed (join)

/-! The recurring controller keeps cycling on every continuation. -/

open Holly.Home.Sixteen (place placed repeating limit)
open Trio (State)
set_option maxRecDepth 12000
open Beacon.Long (test count)

def layers : Nat → Row
  | 0 => fun _ => false
  | k+1 => setup (layers k)

def control : Row := fun j => if j<0 then layers ((-j).toNat/1048576+1) j else false

theorem enough (i k : Nat) (j : Int) (l : j<0)
    (a : -j≤1048576*↑i) (b : -j≤1048576*↑k) :
    layers i j=layers k j := by
  induction i generalizing k j with
  | zero => omega
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [layers,layers]
      apply same l
      intro u p q
      exact ih _ _ q (by omega) (by omega)

theorem released : LeftEq control (setup control) := by
  intro j l
  rw [control,if_pos l,layers]
  apply same l
  intro u p q
  rw [control,if_pos q]
  exact enough _ _ _ q (by omega) (by omega)

def Armed (x : Row) := Ready x control 5
def phase (m : Nat) := decide (m%2=1)
def reg (x : Row) (m : Nat) : State := if m=0 then 2 else remembered (Octet.sample x)

variable {x : Row} {b : Bool}

theorem flip (m : Nat) : phase (m+1)=(!phase m) := by
  unfold phase
  by_cases h : m%2=1
  · rw [decide_eq_true h,decide_eq_false (by omega)];rfl
  rw [decide_eq_false h,decide_eq_true (by omega)];rfl

theorem advance (x : Row) (m : Nat) :
    next (phase m) (reg x m) (Octet.sample (run x (1048576*m)))=reg x (m+1) := by
  cases m
  · rw [Nat.mul_zero,show run x 0=x by rfl,reg,reg,if_pos rfl,if_neg (by decide)]
    exact (by decide +kernel : ∀a,next (phase 0) 2 a=remembered a) _
  rw [reg,if_neg (Nat.succ_ne_zero _),reg,if_neg (Nat.succ_ne_zero _)]
  exact (by decide +kernel : ∀d a b,next d (remembered a) b=remembered a) _ _ _

theorem visit (g : Armed x) (m : Nat) :
    Ready (run x (1048576*m)) control (Octet.encode 2 (phase m) (reg x m)) := by
  induction m with
  | zero =>
    rw [show Octet.encode 2 (phase 0) (reg x 0)=5 by rw [reg,if_pos rfl];decide]
    exact g
  | succ m ih =>
    rw [Nat.mul_succ,run_add,flip,←advance]
    exact step ⟨ih.base.trans released,ih.word⟩

theorem loaded (g : Armed x) (m : Nat) :
    Ready (run x (1048576*m)) (setup control) (Octet.encode 2 (phase m) (reg x m)) :=
  ⟨(visit g m).base.trans released,(visit g m).word⟩

theorem active (g : Armed x) : Cycle.Active x 1048576 := by
  refine ⟨by decide,?_,?_⟩
  · intro i h
    exact ((visit g 1).base i h).trans (g.base i h).symm
  intro n
  have f := (visit g n).word
  have u := (visit g (n+1)).word
  rw [flip,Nat.mul_succ] at u
  let j := Octet.probe (phase n) (reg x n) (reg x (n+1))
  obtain ⟨b,c,r,l⟩ := Octet.apart (phase n) (reg x n) (reg x (n+1))
  change j<12 at r
  refine ⟨↑j,by omega,by omega,?_⟩
  have k := f j (by omega)
  have m := u j (by omega)
  rw [Int.zero_add] at k m
  exact fun e => l (k.trans (e.trans m.symm))

theorem exterior :
    ∃a p,0<p ∧ a+p≤limit 1048576 1048576 ∧ Birch.Exterior control a p := by
  have z : Armed (place control 5) := placed _ _
  apply repeating (i:=5) (by decide) (by decide)
  intro j l
  rw [Fir.view,Int.sub_self,Int.zero_add]
  exact (visit z 1).base _ l

theorem watch (g : Armed x) (f : flight x b) (dense : Bool) (m u : Nat) (l : u<1048576) :
    test count dense x (1048576*m+u) ↔
      (m%2=0 ∧ 0<m ∧ b=false) ∧ u=16671 := by
  have z := blank (loaded g (m+1))
  rw [Nat.mul_succ,run_add] at z
  rw [Beacon.Long.shift,detector (loaded g m) z dense l,reg,phase,
    sample (y:=chamber control) ⟨g.base.trans released,g.word⟩ f,decide_eq_false_iff_not]
  by_cases e : m=0
  · subst m;simp
  rw [if_neg e]
  cases b <;> simp [remembered] <;> omega

theorem alarm (g : Armed x) (f : flight x b) (dense : Bool) (t : Nat) :
    test count dense x t ↔ b=false ∧ ∃k,t=2097152*(k+1)+16671 := by
  have z := watch g f dense (t/1048576) (t%1048576) (by omega)
  rw [Nat.div_add_mod] at z
  rw [z]
  constructor
  · rintro ⟨⟨_,_,e⟩,_⟩
    exact ⟨e,t/2097152-1,by omega⟩
  rintro ⟨e,k,rfl⟩
  exact ⟨⟨by omega,by omega,e⟩,by omega⟩

end Rule30.TrackChime.Vane
