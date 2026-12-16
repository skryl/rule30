import Rule30.TagRelayTwin

/-! The exact source queues, both stopping tests, and why the
previous record alone cannot diagnose emptiness. -/
namespace Rule30.TagRelay.Veto.Twin
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Rotor.Front.Pair.Compass.Siren (after add)
open QueueVeto (trial)

def empty (r s : Nat) (a b : Bool) (k : Nat) :=
  CTS.halted (after (beginAt r s a b) k)
def timeToEmpty (a : Bool) := if a then 8 else 5
def due (r s : Nat) (u : Bool) (k : Nat) :=
  done r s≤k ∧ (k-done r s)%5=u.toNat

variable {r s k j : Nat} {a b u : Bool}

theorem remains (g : empty r s a b k) (l : k≤j) : empty r s a b j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  unfold empty CTS.halted at *
  clear l
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [←Nat.add_assoc,add]
    change (CTS.next _).tape=[]
    rw [CTS.next,ih];exact ih

private theorem afterLap (a b : Bool) (j : Nat) :
    (after (survivor a b) j).tape=[] ↔ a=b ∧ timeToEmpty a≤j := by
  have u : ∀x y : Bool,∀n : Fin 15,
      (after (survivor x y) n.val).tape=[] ↔ x=y ∧ timeToEmpty x≤n.val := by
    decide +kernel
  rw [loops,u a b ⟨_,slot_lt j⟩]
  have : timeToEmpty a≤8 := by cases a <;> decide
  dsimp only
  exact and_congr Iff.rfl (by unfold slot;split <;> omega)

theorem exactEmpty (r s : Nat) (a b : Bool) (k : Nat) :
    empty r s a b k ↔ a=b ∧ done r s+timeToEmpty a≤k := by
  by_cases l : k<done r s
  · apply iff_of_false _ (by omega)
    intro h
    have q := remains h (Nat.le_of_lt l)
    rw [empty,CTS.halted,resumed] at q
    cases a <;> cases b <;> contradiction
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [empty,CTS.halted,add,resumed,afterLap,Nat.add_le_add_iff_left]

theorem halts (r s : Nat) (a b : Bool) :
    Halts CTS.next CTS.halted (beginAt r s a b) ↔ a=b :=
  ⟨fun ⟨k,h⟩ => ((exactEmpty r s a b k).mp h).1,fun h =>
    ⟨_,(exactEmpty r s a b _).mpr ⟨h,Nat.le_refl _⟩⟩⟩

theorem active (r s : Nat) (a b : Bool) (g : due r s false k) :
    register r s a b k=4 ↔ alert a b=true := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le g.1
  rw [due,Nat.add_sub_cancel_left] at g
  rw [inLap,encode,if_neg (by have : j%5=0 := g.2;omega),←reported r s a b j,flagged,
    and_iff_right (by unfold done;omega)]

theorem stopped (r s : Nat) (a b : Bool) (g : due r s true k) :
    register r s a b k=4 ↔ empty r s a b k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le g.1
  rw [due,Nat.add_sub_cancel_left] at g
  have z : j%5=1 := g.2
  have e : ∀i : Value,invert i=4 ↔ i=3 := by decide
  rw [inLap,encode,if_pos z,e,exactEmpty,Nat.add_le_add_iff_left]
  have m : ∀u v : Bool,∀q : Fin 11,q.val%5=1 →
      (cell u v q.val=3 ↔ u=v ∧ timeToEmpty u≤q.val) := by decide +kernel
  by_cases x : j<11
  · exact m a b ⟨j,x⟩ z
  have h : cell a b j=cell a b 11 := by
    simp [cell,show j≠0 by omega,show j≠1 by omega,show ¬j≤6 by omega,show ¬j≤1 by omega]
  rw [h]
  cases a <;> cases b <;> simp [cell,alert,timeToEmpty] <;> omega

theorem previous (r s : Nat) (a b c d : Bool)
    (h : alert a b=alert c d) (t : Nat) :
    run (Pins.board r s a b) t sensor=run (Pins.board r s c d) t sensor := by
  by_cases l : t<78
  · apply light_cone
    intro i _ u
    apply Classical.byContradiction
    intro w
    have := (Pins.common (Pins.west r s) a b c d i).mp w
    unfold sensor at u;omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [run_add,run_add]
  apply Classical.byContradiction
  intro w
  have v := (Radix.Station.Ready.compare (Pins.loaded r s a b) (Pins.loaded r s c d) k).mp w
  apply v.2
  apply Bool.eq_iff_iff.mpr
  simp only [Veto.stateAt,decide_eq_true_eq,ne_eq,flagged,h]

theorem obstruction (r s : Nat) :
    (∀t,run (Pins.board r s false false) t sensor=run (Pins.board r s true false) t sensor) ∧
    Halts CTS.next CTS.halted (beginAt r s false false) ∧
    ¬Halts CTS.next CTS.halted (beginAt r s true false) :=
  ⟨previous _ _ _ _ _ _ rfl,(halts _ _ _ _).mpr rfl,
    fun h => Bool.false_ne_true ((halts _ _ _ _).mp h).symm⟩

end Rule30.TagRelay.Veto.Twin
