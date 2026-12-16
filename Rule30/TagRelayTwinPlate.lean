import Rule30.TagRelayTwinVeto

/-! Finish a finite section with a single extra contact that takes
every label away from the two alarms. The generic history argument
applies to both unedited rows and permitted edits. -/
namespace Rule30.TagRelay.Veto.Twin.Plate
open HiddenTile HiddenTile.Holly
open HiddenTile.Holly.Home hiding date
open Pins (date)
open Prefix (card)
open Permit (Trace)
open Head (triple)

def closing := (contact 0).control
def program (r s n : Nat) : Radix.Station.Program :=
  fun k => if k<n then script r s k else closing
def cards (r s n : Nat) : Stock.Script := fun k => card (program r s n k)
def labels (r s n : Nat) (a b : Bool) (k : Nat) :=
  if k≤n then register r s a b k else closing.next (register r s a b n)
def board (r s n : Nat) (a b : Bool) :=
  Pins.face (Stock.tape (cards r s n) (n+1) 0) a b
def Ready (x : Row) (r s n : Nat) (a b : Bool) :=
  Stock.Ready (run x 78) (cards r s n) (n+1) 0 (triple a b true)
def observed (r s n : Nat) (f : Nat → Value) (u : Bool) (t : Nat) :=
  ∃k,k<n ∧ t=anchor k ∧ due r s u k ∧ f k=4

variable {x : Row} {r s n k : Nat} {a b u : Bool} {w : Trace} {f : Nat → Value}

theorem installed (r s n : Nat) (a b : Bool) : Ready (board r s n a b) r s n a b :=
  Pins.restored _ _ _

theorem labels_next (r s n : Nat) (a b : Bool) (l : k≤n) :
    labels r s n a b (k+1)=(cards r s n k).step (labels r s n a b k) := by
  change _=(program r s n k).next _
  rw [program,labels,labels,if_pos l]
  by_cases z : k<n
  · rw [if_pos z,if_pos (by omega)]
    exact (trace r s a b k).2.symm
  rw [if_neg z,if_neg (by omega),show k=n by omega]

theorem value (r s n : Nat) (a b : Bool) (l : k≤n+1) :
    Stock.value (cards r s n) (triple a b true) k=labels r s n a b k := by
  induction k with
  | zero => rw [labels,if_pos (by omega),beforeEnd _ _ _ _ (by omega),reg,if_pos (by omega)];rfl
  | succ k ih =>
    rw [Stock.value,state,Nat.zero_add,labels_next _ _ _ _ _ (by omega)]
    exact congrArg (cards r s n k).step (ih (by omega))

theorem reset (r s n : Nat) (a b : Bool) : labels r s n a b (n+1)≠4 := by
  rw [labels,if_neg (by omega)]
  exact (by decide : ∀i : Value,closing.next i≠4) _

theorem keyed (g : (program r s n k).next=(target u).next) : k<n ∧ due r s u k := by
  rw [program] at g
  split at g
  · exact ⟨by assumption,scheduled g⟩
  have h := congrFun g 0
  rw [show (target u).next 0=3 from (by decide : ∀b,(target b).next 0=3) u] at h
  contradiction

theorem named (l : k<n) (g : due r s u k) : program r s n k=target u := by
  rw [program,if_pos l,assigned g]

theorem stage (g : Stock.History (cards r s n) (n+1) w f) (l : k≤n+1) (e : f k=4)
    (z : f (n+1)≠4) :
    Radix.Station.Round (w (period*k)) 4 (program r s n k)
      (Stock.tape (cards r s n) (n+1) (k+1)) := by
  have h := (g.stage k l).round (by
    apply Nat.lt_of_le_of_ne l
    intro t
    exact z (t ▸ e))
  rw [e] at h
  exact h

theorem alarms (g : Stock.History (cards r s n) (n+1) w f) (z : f (n+1)≠4)
    (h : ∀t,detector.fires (w t) ↔ Stock.marked (n+1) f t) (u : Bool) (t : Nat) :
    ((alarm u).fires (w t) ↔ observed r s n f u t) ∧
    (columnWord u w t ↔ observed r s n f u t) := by
  constructor
  · constructor
    · intro a
      obtain ⟨k,l,rfl,e⟩ := (h t).mp (Scope.short a)
      rw [anchor,g.launch _ l] at a
      have q := keyed (Scope.window_map (stage g l e z) a)
      exact ⟨k,q.1,rfl,q.2,e⟩
    rintro ⟨k,l,rfl,p,e⟩
    have q := stage g (k:=k) (by omega) e z
    rw [named l p] at q
    rw [anchor,g.launch _ (by omega)]
    exact Scope.show_window q
  constructor
  · intro a
    have b : Permit.heard w t := fun j v =>
      (a j (by omega)).trans (confirmed (Scope.ref (target u)).shows j v)
    obtain ⟨k,l,rfl,e⟩ := (g.vertical _).mp b
    have y : heard u (w (period*k)) 965 := by
      intro j jh
      rw [←g.column k l _ (Or.inl (by unfold period;omega)),←Nat.add_assoc]
      exact a j jh
    have q := keyed (Scope.heard_map (stage g l e z) y)
    exact ⟨k,q.1,rfl,q.2,e⟩
  rintro ⟨k,l,rfl,p,e⟩ j v
  have q := stage g (k:=k) (by omega) e z
  rw [named l p] at q
  rw [anchor,Nat.add_assoc,g.column k (by omega) _ (Or.inl (by unfold period;omega))]
  exact Scope.show_temporal q j v

end Rule30.TagRelay.Veto.Twin.Plate
