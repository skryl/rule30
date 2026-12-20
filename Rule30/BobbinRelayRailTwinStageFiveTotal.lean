import Rule30.BobbinRelayRailTwinStageFiveMerge

/-!
Every total map on the five raw states has a forward command block.
Replacing one repeated image with an unused image reduces the number
of holes. Prepending one directed merge recovers the requested map.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

def vacant (g : State → State) (i : State) := if ∀j,i≠g j then 1 else 0
def holes (g : State → State) := vacant g 0+vacant g 1+vacant g 2+vacant g 3+vacant g 4

theorem small (g : State → State) : holes g ≤ 4 := by
  have l (i : State) : vacant g i≤1 := by unfold vacant;split <;> decide
  have z : vacant g (g 0)=0 := if_neg (fun h => h 0 rfl)
  have a := l 0
  have b := l 1
  have c := l 2
  have d := l 3
  have e := l 4
  unfold holes
  rcases cases5 (g 0) with h|h|h|h|h <;> rw [h] at z <;> omega

theorem decrease (g : State → State) (a b u : State) (ne : a≠b) (eq : g a=g b)
    (new : ∀i,u≠g i) :
    let h := fun i => if i=a then u else g i
    holes h<holes g := by
  let h := fun i => if i=a then u else g i
  have le (i : State) : vacant h i≤vacant g i := by
    unfold vacant
    split
    · rename_i r
      have s (j : State) : i≠g j := by
        by_cases y : j=a
        · rw [y,eq]
          simpa [h,Ne.symm ne] using r b
        simpa [h,y] using r j
      rw [if_pos s];exact Nat.le_refl 1
    exact Nat.zero_le _
  have x : vacant h u=0 := if_neg (fun z => z a (by simp [h]))
  have y : vacant g u=1 := if_pos new
  have d0 := le 0
  have d1 := le 1
  have d2 := le 2
  have d3 := le 3
  have d4 := le 4
  change holes h<holes g
  unfold holes
  rcases cases5 u with e|e|e|e|e <;> rw [e] at x y <;> omega

theorem totalBound (g : State → State) :
    ∃w, ticks w≤392+104*holes g ∧ span w≤568+152*holes g ∧ ∀i,apply w i=g i := by
  generalize h : holes g=z
  induction z using Nat.strongRecOn generalizing g with
  | ind z ih =>
    by_cases inj : Rail.OneToOne g
    · obtain ⟨a,b,e⟩ := full g inj
      exact ⟨compile g,by omega,by omega,e⟩
    have miss := fresh g inj
    let u := unused (g 0) (g 1) (g 2) (g 3) (g 4)
    unfold Rail.OneToOne at inj
    obtain ⟨a,h'⟩ := Classical.not_forall.mp inj
    obtain ⟨b,h''⟩ := Classical.not_forall.mp h'
    have eq : g a=g b := Classical.byContradiction (fun e => h'' (fun q => False.elim (e q)))
    have ne : a≠b := fun e => h'' (fun _ => e)
    let f := fun i => if i=a then u else g i
    have lt : holes f<z := by rw [←h];exact decrease g a b u ne eq miss
    obtain ⟨w,t,d,k⟩ := ih (holes f) lt f rfl
    have q := (merged a b 0).2
    refine ⟨merge a b++w,?_,?_,?_⟩
    · rw [addTicks];omega
    · rw [addSpan];omega
    intro i
    rw [append,(merged a b i).1,k]
    by_cases e : i=a
    · simp [f,e,Ne.symm ne,eq]
    simp [f,e]

theorem complete (g : State → State) :
    ∃w, ticks w≤808 ∧ span w≤1176 ∧ ∀i,apply w i=g i := by
  obtain ⟨w,a,b,c⟩ := totalBound g
  have d := small g
  exact ⟨w,by omega,by omega,c⟩

theorem allMaps (g : State → State) :
    ∃w, ticks w≤808 ∧ span w≤1176 ∧
      ∀ {x s : Tape} {n : Nat} {a : State},2≤n → Holds x n a → drop x (n+4)=load w s →
        Holds (steps x (ticks w)) (n+span w) (g a) ∧ drop (steps x (ticks w)) (n+span w+4)=s := by
  obtain ⟨w,t,d,e⟩ := complete g
  refine ⟨w,t,d,?_⟩
  intro x s n a hn h r
  rw [←e]
  exact run w hn h r

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Five
