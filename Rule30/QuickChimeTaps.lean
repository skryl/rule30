import Rule30.QuickChimeLimit

/-! Lower bounds for any predicate of fixed offsets at the shortest
history length. Compare an isolated pair of pulses with an all-negative
trace begun in an unconstrained gap. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Ear
open Rule30.HiddenTile.Oak (wave)
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

abbrev Judge := (Fin 149218 → Bool) → Prop
def uses (p : Judge) (s : List Nat) :=
  ∀f g : Fin 149218 → Bool, (∀i : Fin 149218,i.val∈s → f i=g i) → p f → p g

def value (i : Nat) :=
  if i<149173 then wave true (48+i) else wave true (i-149173)

def conflict (i d : Nat) :=
  d≤i ∧ i≤d+121714 ∧ value i≠wave false (i-d)

instance (i d : Nat) : Decidable (conflict i d) := by unfold conflict;infer_instance

def erase (d u : Nat) : Row := fun _ =>
  if u<158405-d ∨ 158405-d+149217<u then trial (fun _ => false) u sensor
  else if 158405≤u ∧ u≤158405+121714 then wave false (u-158405)
  else value (u-(158405-d))

theorem eraseSpec (d : Nat) (l : 1≤d) (h : d≤27502) :
    Signals (erase d) (fun _ => false) := by
  intro k j v
  unfold erase
  split
  · exact trialSpec (fun _ => false) k j v
  have eq : k=1 := by unfold anchor period at *;omega
  subst k
  rw [if_pos (by unfold anchor period;omega)]
  rw [show anchor 1+j-158405=j by unfold anchor period;omega]


theorem sample (i : Fin 149218) : trial twinsOnly (9232+i.val) sensor=value i.val := by
  unfold trial value
  by_cases h : i.val<149173
  · simp only [if_pos h,show (9232+i.val-9184)/149221=0 by omega,
      if_pos (by unfold anchor period;omega : anchor 0≤9232+i.val),
      show 9232+i.val-anchor 0=48+i.val by unfold anchor period;omega]
    rfl
  simp only [if_neg h,show (9232+i.val-9184)/149221=1 by omega,
    if_pos (by unfold anchor period;omega : anchor 1≤9232+i.val),
    show 9232+i.val-anchor 1=i.val-149173 by unfold anchor period;omega]
  rfl

variable {p : Judge} {s : List Nat}

theorem pinned (e : exactFor 149218 p) : scan 149218 p (trial twinsOnly) 9232 := by
  obtain ⟨t,h⟩ := (e _ _ (trialSpec twinsOnly)).mpr ⟨0,rfl,rfl⟩
  have w := bounds e h
  rw [show (9232:Nat)=t by omega];exact h

theorem endpoint (e : exactFor 149218 p) (v : uses p s) (a : Nat) :
    ∃i : Fin 149218,i.val∈s ∧ trial twinsOnly (9232+i.val) sensor≠
      trial (single a) (9232+i.val) sensor := by
  apply Classical.byContradiction
  intro q
  apply misses a
  refine (e _ _ (trialSpec (single a))).mp ⟨9232,?_⟩
  exact v _ _ (fun i m => Classical.byContradiction fun n => q ⟨i,m,n⟩) (pinned e)


theorem ends (e : exactFor 149218 p) (v : uses p s) : 0∈s ∧ 149217∈s := by
  obtain ⟨i,g,h⟩ := endpoint e v 1
  obtain ⟨j,a,b⟩ := endpoint e v 0
  have c := separated _ _ (by decide : 1≤1) h
  have f := separated _ _ (by decide : 0≤1) b
  rw [show i.val=0 by omega] at g
  rw [show j.val=149217 by omega] at a
  exact ⟨g,a⟩

theorem must (e : exactFor 149218 p) (v : uses p s) {d : Nat} (l : 1≤d) (h : d≤27502) :
    ∃i∈s,i<149218 ∧ conflict i d := by
  apply Classical.byContradiction
  intro m
  have a : scan 149218 p (erase d) (158405-d) := by
    unfold scan
    have k := pinned e
    unfold scan at k
    refine v _ _ ?_ k
    intro i w
    dsimp only
    rw [sample,erase,if_neg (by omega)]
    split
    · rw [show 158405-d+i.val-158405=i.val-d by omega]
      exact Classical.byContradiction fun f => m ⟨i.val,w,i.isLt,by omega,by omega,f⟩
    rw [Nat.add_sub_cancel_left]
  obtain ⟨_,b,_⟩ := (e _ _ (eraseSpec d l h)).mp ⟨_,a⟩
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Recur.Ear
