import Rule30.DoubleRelayRenew

/-! The source may empty exactly at the end of a six-bit output region.
A live next round starts in phase zero, while a halted source freezes. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Renew
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

variable (s : Supply) (f : Route) (z : Bits)

def Good (k p : Nat) :=
  let t := source s f z (phases s.later*k+p)
  let w := spin f z k
  t.tape=(w.map (fun y => queue (Fresh.old s k) s.later f y p)).getD [] ∧
    (w≠none → t.phase.val=p%phases s.later)

theorem initial : Good s f z 0 0 := by
  dsimp only [Good]
  rw [Nat.mul_zero,spin,Nat.zero_mod]
  exact ⟨rfl,fun _ => rfl⟩

theorem step (k p : Nat) (l : p<phases s.later) (a : Good s f z k p) :
    Good s f z k (p+1) := by
  dsimp only [Good] at a ⊢
  have v (i : Nat) : source s f z (i+1)=CTS.next (source s f z i) := Admission.succ _ _
  rw [←Nat.add_assoc,v]
  cases e : spin f z k with
  | none =>
    rw [e] at a
    have u : (source s f z (phases s.later*k+p)).tape=[] := a.1
    simp [CTS.next,u]
  | some y =>
    rw [e] at a
    have w : (source s f z (phases s.later*k+p)).tape=queue (Fresh.old s k) s.later f y p :=
      a.1
    have u := (a.2 (by simp)).trans (Nat.mod_eq_of_lt l)
    obtain ⟨ne,g⟩ := advance (Fresh.old s k) s.later f y (Fresh.old_length _ _) p l
    simp only [CTS.next,w,Option.map_some,Option.getD_some,←g]
    cases c : queue (Fresh.old s k) s.later f y p with
    | nil => contradiction
    | cons b t =>
      simp only [Serial.pop]
      constructor
      · change (if b then t++rule s.later f _ else t)=_
        rw [u]
        rw [c] at g
        exact g
      exact fun _ => by rw [u];rfl

theorem inside (k : Nat) (a : Good s f z k 0) (p : Nat) (l : p≤phases s.later) :
    Good s f z k p := by
  induction p with
  | zero => exact a
  | succ p ih => exact step s f z k p (by omega) (ih (by omega))

theorem reset (k : Nat) (a : Good s f z k (phases s.later)) : Good s f z (k+1) 0 := by
  dsimp only [Good] at a ⊢
  rw [Nat.mul_succ,Nat.add_zero,spin,Nat.zero_mod]
  cases e : spin f z k with
  | none => rw [e] at a;exact ⟨a.1,by simp⟩
  | some y =>
    rw [e] at a
    have w := a.1
    have g := a.2 (by simp)
    rw [Nat.mod_self] at g
    change _ = queue (Fresh.old s k) s.later f y (phases s.later) at w
    rw [finish,again] at w
    rw [show (some y).bind f=f y by rfl]
    refine ⟨?_,fun _ => g⟩
    rw [w]
    cases f y with
    | none => rfl
    | some u =>
      have d : Fresh.old s (k+1)=s.later := by simp [Fresh.old]
      rw [d];rfl

theorem round (k : Nat) : Good s f z k 0 := by
  induction k with
  | zero => exact initial _ _ _
  | succ k ih => exact reset s f z _ (inside _ _ _ _ ih _ (Nat.le_refl _))

theorem reached (k p : Nat) (l : p<phases s.later) :
    (source s f z (phases s.later*k+p)).tape=
      ((spin f z k).map (fun y => queue (Fresh.old s k) s.later f y p)).getD [] :=
  (inside _ _ _ _ (round s f z k) _ (Nat.le_of_lt l)).1

theorem empty (k p : Nat) (l : p<phases s.later) :
    CTS.halted (source s f z (phases s.later*k+p)) ↔ spin f z k=none := by
  rw [CTS.halted,reached _ _ _ _ _ l]
  cases spin f z k with
  | none => simp
  | some u => simp [(advance _ _ f u (Fresh.old_length s k) p l).1]

theorem halts :
    Halts CTS.next CTS.halted (CTS.initial (tag s.later f) (start s.initial z)) ↔
      ∃ k,spin f z k=none := by
  have a : 0<phases s.later := by unfold phases;omega
  constructor
  · rintro ⟨i,e⟩
    change CTS.halted (source s f z i) at e
    rw [←Nat.div_add_mod i (phases s.later)] at e
    exact ⟨_,(empty _ _ _ _ _ (Nat.mod_lt _ a)).mp e⟩
  rintro ⟨k,e⟩
  exact ⟨_,(empty s f z k 0 a).mpr e⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.Renew
