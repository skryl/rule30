import Rule30.BobbinLogicPendulumClock

/-! The state includes a regenerated marker and an active data
segment on each synchronized sweep. A high with residue 3 consumes
an actual source command that appends a single zero. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Pendulum
open Branch (jump)
open Energy (threes)
set_option Elab.async false

def minimum (t : Nat) := if t%3=0 then 5 else if t%3=1 then 6 else 4

variable {t n : Nat} {d : Digit}

theorem Sync.before (h : Sync n (t+1)) : Sync n t :=
  fun _ e => h _ (Nat.le_trans e (Nat.le_succ _))

theorem Sync.segment (h : Sync n (t+1)) :
    ∃r,(turns (start n) t).ones=r++marker (t+1) ∧ (send (beat t) r).write=2 := by
  obtain ⟨r,e⟩ := suffix h.before
  have a := h (t+1) (Nat.le_refl _)
  change (turn (turns (start n) t)).write=_ at a
  have g : (turns (start n) t).write=beat t := h.before _ (Nat.le_refl _)
  rw [turn,g,e,send.append] at a
  change (send (send (beat t) r).write (marker (t+1))).write=_ at a
  have b : (send 2 (marker (t+1))).write=beat (t+1) := by rw [marker.table]
  refine ⟨r,e,?_⟩
  rw [Affine.endAt] at a b
  exact (show ∀i j k : Digit,i+k=j+k → i=j by decide) _ _ _ (a.trans b.symm)

theorem compensate (t : Nat) (r : Tape) (h : (send (beat t) r).write=2) :
    minimum t≤threes (r++marker (t+1)) := by
  rw [Energy.threes.join]
  rw [Affine.endAt] at h
  change beat t+jump r=2 at h
  have c : (jump r).val≤threes r := by
    rw [←Energy.threes.cursor]
    exact Nat.mod_le _ _
  have z : t%3=0 ∨ t%3=1 ∨ t%3=2 := by omega
  unfold minimum marker
  unfold beat at h
  rcases z with z|z|z
  · rw [z] at h
    have u := (show ∀i : Digit,3+i=2 → i.val=4 by decide) _ h
    rw [z,show (t+1)%3=1 by omega]
    change 5≤threes r+1
    omega
  · rw [z] at h
    have u := (show ∀i : Digit,3+i=2 → i.val=4 by decide) _ h
    rw [z,show (t+1)%3=2 by omega]
    change 6≤threes r+2
    omega
  rw [z] at h
  have u := (show ∀i : Digit,4+i=2 → i.val=3 by decide) _ h
  rw [z,show (t+1)%3=0 by omega]
  change 4≤threes r+1
  omega

theorem Sync.burst (h : Sync n (t+1)) :
    minimum t≤threes (turns (start n) t).ones := by
  obtain ⟨r,e,a⟩ := h.segment
  rw [e];exact compensate t _ a

theorem Sync.live (h : Sync n t) : (turns (start n) t).ones≠[] := by
  obtain ⟨r,e⟩ := suffix h
  intro g
  rw [e,List.append_eq_nil_iff] at g
  have c := g.2
  unfold marker at c
  split at c
  · contradiction
  split at c <;> contradiction

theorem Forever.live (h : Forever n) : ¬drains (start n) := by
  rintro ⟨t,a⟩
  exact (h t).live a

end Rule30.ForwardLoom.Bobbin.Fifo.Pendulum
