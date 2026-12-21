import Rule30.GridRevisitMajorityTrailPhaseOrbit

/-!
Two independent raw cells after an arbitrary phase word. The second cell uses the first during the same orbit. The complete state is distinguishable on that second ray in a window shorter than twice the phase period plus one.
-/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage Field.Pair.BoundaryPulse
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
set_option Elab.async false

namespace Trail.Phase
variable {x y s : Tape} {u v : List Bool} {k p r t : Nat} {a b c d : Bool}

theorem atPhase.repeats (h : atPhase x k r) (t : Nat) (i : Nat) (l : i≤pin k) :
    steps x (t+2^(k+1)) i=steps x t i := by
  rw [h.live _ _ l,h.live _ _ l,←Nat.add_assoc,reset _ _ _ l]

theorem atPhase.returns (h : atPhase x k r) :
    ∀t, present x k t=present x k (t+2^(k+2)) := by
  let w := 2^(k+1)
  have eq : ∀i<pin k+1,steps x w i=x i := by
    intro i l
    simpa [steps,w] using h.repeats 0 i (by omega)
  have z : ∀i<pin k+2,steps x (w+w) i=x i := by
    intro i l
    by_cases e : i<pin k+1
    · rw [steps_add,Machine.Fixed.tickSame eq _ i e,eq i e]
    rw [show i=pin k+1 by omega,steps_add]
    cases a : steps x w (pin k+1)==x (pin k+1)
    · have u : steps x w (pin k+1)= !x (pin k+1) :=
        (by decide : ∀a b : Bool,(a==b)=false → a= !b) _ _ a
      have p (t : Nat) : steps (steps x w) t (pin k+1)= !steps x t (pin k+1) := by
        induction t with
        | zero => exact u
        | succ t ih =>
          rw [steps,steps]
          exact delta (Machine.Fixed.tickSame eq _) ih
      rw [p,u,Bool.not_not]
    · have u : steps x w (pin k+1)=x (pin k+1) := eq_of_beq a
      have p : ∀j<pin k+2,steps x w j=x j := by
        intro j l
        by_cases g : j<pin k+1
        · exact eq j g
        rw [show j=pin k+1 by omega,u]
      rw [Machine.Fixed.tickSame p _ _ (by omega),u]
  intro t
  rw [Nat.pow_succ 2 (k+1),Nat.mul_two,Nat.add_comm t,←present_add]
  exact (present_agree (fun i l=>z _ (by omega)) t).symm

theorem tagged (h : u.length=k+1) (a : Bool) (s : Tape) :
    atPhase (board u a s) k (time u) := by
  intro i w
  have e := retained u a s 0
  rw [h,span,steps] at e
  exact e i (by omega)

theorem locates (h : u.length=k+1) (f : v.length=k+1) (l : 0<k)
    (e : ∀t,present (board u a x) k t=present (board v b y) k t) : u=v ∧ a=b := by
  have p := tagged h a x
  have q := tagged f b y
  have w := small u
  have z := small v
  rw [h] at w
  rw [f] at z
  have eq : time u=time v := by
    rcases Nat.lt_trichotomy (time u) (time v) with t | t | t
    · exact False.elim (different_shifts l t z p q e)
    · exact t
    exact False.elim (different_shifts l t w q p (fun j=>(e j).symm))
  have g := unique_time (h.trans f.symm) eq
  subst v
  refine ⟨rfl,?_⟩
  apply Classical.byContradiction
  intro ne
  have f : ∀i<pin k+1,board u a x i=board u b y i :=
    fun i m=>(p i (by omega)).trans (q i (by omega)).symm
  have flipbit (j : Nat) :
      steps (board u a x) j (pin k+1)= !steps (board u b y) j (pin k+1) := by
    induction j with
    | zero =>
      rw [steps,steps,←show span u.length=pin k+1 by rw [h,span],read,read]
      exact (by decide : ∀a b : Bool,a≠b → a= !b) _ _ ne
    | succ j ih =>
      rw [steps,steps]
      exact delta (Machine.Fixed.tickSame f j) ih
  have t := e (2^(k+1)-time u)
  have i := p.restart w
  have j := q.restart w
  rw [present,present,flipbit,i _ (Nat.le_refl _),j _ (Nat.le_refl _)] at t
  have b := positive k
  simp [spike,show pin k≠0 by omega] at t

def pair (u : List Bool) (a c : Bool) := board u a (fun _=>c)
def dual (u : List Bool) (a c : Bool) (s : Tape) :=
  Rec.concat (pair u a c) (span u.length+2) s

theorem visible (h : u.length=k+1) (f : v.length=k+1) (l : 0<k)
    (ne : (u,a,c)≠(v,b,d)) :
    ∃j,j≤2^(k+2) ∧ steps (pair u a c) j (pin k+2) ≠ steps (pair v b d) j (pin k+2) := by
  apply Classical.byContradiction
  intro e
  let p := pair u a c
  let q := pair v b d
  have eq (j : Nat) (w : j≤2^(k+2)) :
      steps p j (pin k+2)=steps q j (pin k+2) := Classical.byContradiction (fun g=>e ⟨j,w,g⟩)
  have z : c=d := by
    have t:=eq 0 (Nat.zero_le _)
    simpa [p,q,pair,board,steps,h,f,span,Rec.concat] using t
  have live (j : Nat) (w : j<2^(k+2)) : present p k j=present q k j := by
    have t:=eq (j+1) w
    rw [steps,steps,push,push,eq j (by omega)] at t
    exact Bool.xor_right_inj.mp t
  have i : atPhase p k (time u) := tagged h _ _
  have j : atPhase q k (time v) := tagged f _ _
  have flow (t : Nat) : present p k t=present q k t := by
    induction t using Nat.strongRecOn with
    | ind t ih =>
      have pos : 0<2^(k+2) := Nat.pow_pos (by decide)
      by_cases w : t<2^(k+2)
      · exact live t w
      have r:=ih (t-2^(k+2)) (by omega)
      rw [i.returns,j.returns,Nat.sub_add_cancel (by omega)] at r
      exact r
  obtain ⟨m,r⟩ := locates h f l flow
  exact ne (by rw [m,r,z])

theorem direct (h : u.length=k+1) (f : v.length=k+1) (l : 0<k)
    (ne : (u,a,c)≠(v,b,d)) (s : Tape) :
    ∃t : Tape,∃m j,∃z : Bool,span u.length+139≤m ∧ m≤span u.length+140 ∧
      j≤2^(u.length+1)+85 ∧ served (dual u a c t) s m j z ∧ served (dual v b d t) s m j (!z) := by
  obtain ⟨i,w,e⟩ := visible h f l ne
  obtain ⟨t,m,j,z,p,g,r,x,y⟩ := bridge (n:=pin k+3) (d:=i) (x:=pair u a c) (y:=pair v b d)
    (by omega) e s
  simp only [dual,h,f,span]
  exact ⟨t,m,j,z,by omega,by omega,Nat.le_trans r (Nat.add_le_add_right w _),x,y⟩

end Trail.Phase

end Rule30.Grid.Revisit.Majority
