import Rule30.CopperGuardMeter

/-!
A single continuously accumulated family of blank-strip counts.
No end scan or waiting after the write is used. A positive reading
still has to coincide with a genuine Queue visit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.CopperGuard
open Pulse (Word)
open Queue (launch panel limit)
open Plan (Target)
open CTS (initial next)
open Siren (after add First earliest)

variable (p : Target) (w : Word)

def High (t : Nat) :=
  let q := panel (target p).prog
  Reading (input p w) q.P q.source t

theorem checkpoint {m t : Nat} (g : At p w m t) :
    High p w t ↔ Seen (launch 0 (encode w))
      (launch (3*m) (after (start p w) m).tape) := by
  obtain ⟨_,n,rfl,h⟩ := clock p w g
  have a : input p w=Queue.install (target p).prog 0 (encode w) := Queue.encoded ..
  rw [High,a,Queue.install,Queue.Panel.deck,interpretation,h]

theorem earlier {m t : Nat} (g : At p w m t) (f : High p w t) :
    ∃ i, 4*i+4≤m ∧ p.marked (after (initial p.prog w) i) := by
  apply (onset p w m).mp
  exact Classical.byContradiction fun h =>
    quiet p w m (clock p w g).1 h ((checkpoint p w g).mp f)

theorem budget (m : Nat) :
    (encode w).length≤m+(after (start p w) m).tape.length := by
  induction m with
  | zero => rw [Nat.zero_add];exact Nat.le_refl _
  | succ m ih =>
    rw [add]
    cases h : after (start p w) m with
    | mk i u =>
      rw [h] at ih
      change _≤m+u.length at ih
      rcases u with _|⟨_|_,s⟩ <;> simp [after,iterateSource,next] <;>
        simp at ih <;> omega

theorem entered (i : Nat) (h : First p (initial p.prog w) i) :
    ∃ v, (after (start p w) (4*i+4)).tape=encode v++flag ∧
      launch 0 (encode w)≤2^(limit (3*(4*i+4)) (encode v)) := by
  obtain ⟨v,f,e⟩ := generated p w i h
  refine ⟨v,?_,?_⟩
  · rw [show 4*i+4=4*i+3+1 by omega,add,f]
    rw [after,iterateSource,iterateSource,Seal.consume,e];rfl
  have b := budget p w (4*i+3)
  rw [f] at b
  change _≤4*i+3+(true::encode v).length at b
  apply Nat.le_trans (Queue.range ..).2
  apply Nat.pow_le_pow_right (by decide)
  rw [List.length_cons] at b
  unfold limit;omega

theorem firstReading (i : Nat) (h : First p (initial p.prog w) i) :
    (∃ t, At p w (4*i+4) t ∧ High p w t) ∧
    (∀ m<4*i+4, ∀ t, At p w m t → ¬High p w t) := by
  obtain ⟨v,e,l⟩ := entered p w i h
  obtain ⟨t,g⟩ := Siren.complete (ready p w) (m:=4*i+4) (by rw [e];simp [flag])
  refine ⟨⟨t,g,(checkpoint p w g).mpr ?_⟩,?_⟩
  · rw [e]
    exact fresh _ _ l
  intro m a u g b
  obtain ⟨j,f,d⟩ := earlier p w g b
  exact h.2 _ (by omega) d

theorem detectsReading :
    Halts next p.marked (initial p.prog w) ↔
      ∃ m t, At p w m t ∧ High p w t := by
  constructor
  · intro h
    obtain ⟨i,g⟩ := (earliest ..).mp h
    exact ⟨_,(firstReading p w i g).1⟩
  rintro ⟨m,t,g,b⟩
  obtain ⟨i,_,d⟩ := earlier p w g b
  exact ⟨i,d⟩

end Rule30.Rotor.Front.Pair.Compass.CopperGuard
