import Rule30.TagRelayVetoSource
import Rule30.TagRelayVetoKeys

/-! A common five-turn tail for all four input assignments. There
is no input-dependent program change. Register 4 records an earlier
mark. The other labels handle the quiet loop and both transient
branches. Every actual head is displayed at the same pin. -/
namespace Rule30.TagRelay.Veto
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Rotor.Front.Pair.Compass.Siren (after add)
open QueueVeto
open Head (triple)

def tail (n : Nat) : Gate :=
  match n%5 with
  | 0 => contact 2
  | 1 => contact 3
  | 2 => contact 4
  | 3 => contact 5
  | _ => keep false

def cell (a b : Bool) (n : Nat) : Value :=
  if alert a b then 4 else if a && !b then 5 else
  if a then (if n=0 then 7 else if n=1 then 2 else if n≤6 then 6 else 3)
  else if n≤1 then 6 else 3

def gate (r s k : Nat) : Gate :=
  if k=place r ∨ k=spare r s then shift
  else if k<size r s then keep (raw r s k)
  else if k<size r s+3 then keep false
  else if k=size r s+3 then contact 0
  else if k=trial r s then contact 1
  else tail (k-done r s)

def program (r s : Nat) : Radix.Station.Program := fun k => (gate r s k).control

def reg (r s : Nat) (a b : Bool) (k : Nat) :=
  if k≤place r then triple a b true
  else if k≤spare r s then triple b true a
  else if k≤trial r s then triple true a b
  else cell a b (k-done r s)

variable {r s k : Nat} {a b : Bool}

theorem available (r s : Nat) (a b : Bool) :
    reg r s a b (trial r s)=triple true a b := by
  have e := bounds r s
  rw [reg,if_neg (by unfold trial;omega),if_neg (by unfold trial;omega),if_pos (by omega)]

theorem reported (r s : Nat) (a b : Bool) (n : Nat) :
    reg r s a b (done r s+n)=cell a b n := by
  have e := bounds r s
  rw [reg,if_neg (by unfold done trial;omega),if_neg (by unfold done trial;omega),
    if_neg (by unfold done;omega),Nat.add_sub_cancel_left]

theorem selected (r s : Nat) : gate r s (trial r s)=contact 1 := by
  have e := bounds r s
  rw [gate,if_neg (by unfold trial;omega),if_neg (by unfold trial;omega),
    if_neg (by unfold trial;omega),if_neg (by unfold trial;omega),if_pos rfl]

theorem issued (r s : Nat) (n : Nat) : gate r s (done r s+n)=tail n := by
  have e := bounds r s
  rw [gate,if_neg (by unfold done trial;omega),if_neg (by unfold done trial;omega),
    if_neg (by unfold done trial;omega),if_neg (by unfold done trial;omega),
    if_neg (by unfold done;omega),Nat.add_sub_cancel_left]

theorem cyclic (r s : Nat) : Radix.Station.Repeats (program r s) (done r s) 5 := by
  refine ⟨by decide,fun k l => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [program,program,Nat.add_assoc,issued,issued,tail,Nat.add_mod_right];rfl

theorem flagged (r s : Nat) (a b : Bool) (k : Nat) :
    reg r s a b k=4 ↔ trial r s<k ∧ alert a b=true := by
  have e := bounds r s
  have h : ∀u v : Bool,triple u v true≠4 ∧ triple u true v≠4 ∧ triple true u v≠4 := by decide
  have t : cell a b (k-done r s)=4 ↔ alert a b=true := by
    rw [cell];repeat' first | split | simp_all
  rw [reg]
  split
  · simp [(h a b).1,show ¬trial r s<k by unfold trial;omega]
  split
  · simp [(h b a).2.1,show ¬trial r s<k by unfold trial;omega]
  split
  · simp [(h a b).2.2,show ¬trial r s<k by omega]
  rw [t,and_iff_right (by omega)]

set_option maxHeartbeats 10000000
set_option maxRecDepth 8000

private theorem finite (a b : Bool) (k : Fin 15) :
    (tail k.val).bit (cell a b k.val)=head (after (survivor a b) k.val) ∧
    (tail k.val).control.next (cell a b k.val)=cell a b (k.val+1) := by
  decide +revert +kernel

theorem steady (a b : Bool) (n : Nat) :
    (tail n).bit (cell a b n)=head (after (survivor a b) n) ∧
    (tail n).control.next (cell a b n)=cell a b (n+1) := by
  have s : tail n=tail (slot n) := by
    rw [tail,tail,show n%5=slot n%5 by unfold slot;split <;> omega]
  have c : cell a b n=cell a b (slot n) ∧ cell a b (n+1)=cell a b (slot n+1) := by
    by_cases l : n<10
    · rw [slot,if_pos l];exact ⟨rfl,rfl⟩
    have h : 10≤slot n := by rw [slot,if_neg l];omega
    have stable (u : Nat) (ge : 10≤u) :
        cell a b u=(if alert a b then 4 else if a && !b then 5 else 3) := by
      simp [cell,show u≠0 by omega,show u≠1 by omega,show ¬u≤6 by omega,show ¬u≤1 by omega]
    rw [stable n (by omega),stable (slot n) h,stable (n+1) (by omega),stable (slot n+1) (by omega)]
    exact ⟨rfl,rfl⟩
  rw [s,c.1,c.2,loops]
  exact finite a b ⟨_,slot_lt n⟩

theorem trace (r s : Nat) (a b : Bool) (k : Nat) :
    (gate r s k).bit (reg r s a b k)=head (after (beginAt r s a b) k) ∧
    (gate r s k).control.next (reg r s a b k)=reg r s a b (k+1) := by
  have e := bounds r s
  by_cases l : k<size r s
  · rw [actual r s a b l,gate]
    by_cases h : k=place r
    · subst k
      rw [if_pos (Or.inl rfl),if_pos rfl,reg,reg,if_pos (by omega),
        if_neg (by omega),if_pos (by omega)]
      exact (by decide : ∀x y : Bool,shift.bit (triple x y true)=x ∧
        shift.control.next (triple x y true)=triple y true x) a b
    by_cases u : k=spare r s
    · subst k
      rw [if_pos (Or.inr rfl),if_neg h,if_pos rfl,reg,reg,if_neg (by omega),
        if_pos (by omega),if_neg (by omega),if_neg (by omega),if_pos (by unfold trial;omega)]
      exact (by decide : ∀x y : Bool,shift.bit (triple y true x)=y ∧
        shift.control.next (triple y true x)=triple true x y) a b
    rw [if_neg (by omega),if_pos l,if_neg h,if_neg u]
    refine ⟨rfl,?_⟩
    change reg r s a b k=reg r s a b (k+1)
    unfold reg trial
    repeat' first | rfl | omega | split
  by_cases z : k<trial r s
  · rw [near r s a b z (by omega),gate,if_neg (by omega),if_neg l]
    have w (j : Nat) (h : size r s≤j) (d : j≤trial r s) :
        reg r s a b j=triple true a b := by
      rw [reg,if_neg (by omega),if_neg (by omega),if_pos d]
    rw [w k (by omega) (by omega),w (k+1) (by omega) (by omega)]
    by_cases u : k<size r s+3
    · rw [if_pos u,if_neg (by omega)]
      exact ⟨rfl,rfl⟩
    have h : k=size r s+3 := by unfold trial at z;omega
    rw [if_neg u,if_pos h,if_pos h]
    exact (by decide : ∀x y : Bool,(contact 0).bit (triple true x y)=x ∧
      (contact 0).control.next (triple true x y)=triple true x y) a b
  by_cases d : k=trial r s
  · subst k
    rw [selected,available,(before _ _ _ _).done,(atTest a b).1,
      show trial r s+1=done r s+0 by rfl,reported]
    exact (by decide : ∀x y : Bool,(contact 1).bit (triple true x y)=alert x y ∧
      (contact 1).control.next (triple true x y)=cell x y 0) a b
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show done r s≤k by unfold done;omega)
  rw [issued,reported,Nat.add_assoc,reported,add,resumed]
  exact steady a b n

end Rule30.TagRelay.Veto
