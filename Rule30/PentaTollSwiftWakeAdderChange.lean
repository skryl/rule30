import Rule30.PentaTollSwiftWakeAdderTrace

/-!
Separate one-cell diagnostics on ray 114. One can reverse the stored
phase after it has settled. The other can reverse the complemented
sum two ticks before the output. With both flags false the definition
reduces to the unedited Rule 30 orbit. Neither diagnostic can affect
the lower digit, the separator or the spatial marker.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
open Carrier
set_option Elab.async false
set_option maxHeartbeats 1700000

structure Check where
  early : Nat
  late : Nat
  first : Bool
  second : Bool

def Check.change (q : Check) (t : Nat) :=
  (q.first && decide (q.early=t)) ^^ (q.second && decide (q.late=t))

def Check.phase (q : Check) (t : Nat) :=
  (q.first && decide (q.early≤t)) ^^ (q.second && decide (q.late≤t))

def alter (x : Row) (f : Bool) (j : Int) := if j=114 then x j ^^ f else x j

def path (b c : Bool) (q : Check) : Nat → Row
  | 0 => input b c
  | t+1 => alter (ray (path b c q t) 1) (q.change (t+1))

def none : Check := ⟨0,0,false,false⟩

theorem plain (b c : Bool) (q : Check) (a : q.first=false) (d : q.second=false)
    (t : Nat) : path b c q t=ray (input b c) t := by
  induction t with
  | zero => rw [path,origin]
  | succ t ih =>
    funext i
    rw [path,ih,←Carrier.add]
    simp [alter,Check.change,a,d]

theorem undisturbed (b c : Bool) (t : Nat) : path b c none t=ray (input b c) t :=
  plain b c none rfl rfl t

theorem west (b c : Bool) (q : Check) (t : Nat) :
    Agree 113 (path b c q t) (ray (input b c) t) := by
  induction t with
  | zero => rw [path,origin];exact fun _ _ => rfl
  | succ t ih =>
    intro j l
    rw [path,alter,if_neg (by omega),ih.after _ _ l,←Carrier.add]

theorem untouched (b c : Bool) (q : Check) {t : Nat} (l : t<q.early) (v : t<q.late) :
    path b c q t=ray (input b c) t := by
  induction t with
  | zero => rw [path,origin]
  | succ t ih =>
    funext j
    rw [path,ih (by omega) (by omega),←Carrier.add]
    simp [alter,Check.change,show q.early≠t+1 by omega,show q.late≠t+1 by omega]

theorem once (b c : Bool) (q : Check) (t : Nat) (j : Int) :
    let x := path b c q t
    path b c q (t+1) j=
      (localRule (x (j-2)) (x (j-1)) (x j) ^^ (decide (j=114) && q.change (t+1))) := by
  dsimp only
  rw [path,alter,show 1=0+1 by decide,advance,origin]
  by_cases e : j=114 <;> simp [e]

theorem Check.next (q : Check) (t : Nat) : q.phase (t+1)=(q.phase t ^^ q.change (t+1)) := by
  have update (b : Bool) (s : Nat) : (b && decide (s≤t+1))=
      ((b && decide (s≤t)) ^^ (b && decide (s=t+1))) := by
    rcases Nat.lt_trichotomy s (t+1) with l|l|l
    · simp [show s≤t+1 by omega,show s≤t by omega,show s≠t+1 by omega]
    · simp [l,show ¬t+1≤t by omega]
    simp [show ¬s≤t+1 by omega,show ¬s≤t by omega,show s≠t+1 by omega]
  unfold Check.phase Check.change
  rw [update,update]
  exact (show ∀ a b c d : Bool,((a ^^ b) ^^ (c ^^ d))=((a ^^ c) ^^ (b ^^ d)) by decide) _ _ _ _

theorem latch (b c : Bool) (q : Check) (p : 610<q.early) (v : 610<q.late)
    {t : Nat} (l : 610≤t) :
    path b c q t 114=(ray (input b c) t 114 ^^ q.phase t) ∧ path b c q t 115=true := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction n with
  | zero =>
    rw [Nat.add_zero,untouched _ _ _ p v,(walls b c (Nat.le_refl _)).2]
    simp [Check.phase,show ¬q.early≤610 by omega,show ¬q.late≤610 by omega]
  | succ n ih =>
    let u := 610+n
    have z : path b c q u 113=false := (west _ _ _ u 113 (by decide)).trans (walls _ _ (by unfold u;omega)).1
    have y : path b c q u 112=ray (input b c) u 112 := west _ _ _ _ _ (by decide)
    rw [←Nat.add_assoc,once,once,advance _ (610+n) 114,q.next]
    change (localRule (path b c q u 112) (path b c q u 113) (path b c q u 114) ^^ q.change (u+1))=
      (localRule (ray (input b c) u 112) (ray (input b c) u 113) (ray (input b c) u 114) ^^
        (q.phase u ^^ q.change (u+1))) ∧
      (localRule (path b c q u 113) (path b c q u 114) (path b c q u 115) ^^ false)=true
    change path b c q u 114=_ ∧ path b c q u 115=_ at ih
    rw [z,y,ih.1,ih.2,(walls _ _ (by unfold u;omega)).1]
    simp [localRule,Bool.xor_assoc,u]

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder
