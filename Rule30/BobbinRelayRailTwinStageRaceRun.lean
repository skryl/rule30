import Rule30.BobbinRelayRailTwinStageRacePlusLow
import Rule30.BobbinRelayRailTwinStageRacePlusHigh
import Rule30.BobbinRelayRailTwinStageRaceMinusLow
import Rule30.BobbinRelayRailTwinStageRaceMinusHigh
import Rule30.BobbinRelayRailTwinStageRenewRun

/-!
Two records of equal width carry a speed marker. One adds 33 or 34
front pulses. The other interchanges those gains. A balanced group
of four adds 134 pulses regardless of the current marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

def word (p : Bool) := if p then plus else minus
def gain (p b : Bool) : Nat := if p=b then 33 else 34
def group (u : Bool) (s : Tape) :=
  Rec.concat (word u) 713 (Rec.concat minus 713
    (Rec.concat (word u) 713 (Rec.concat minus 713 s)))
def rate (u b : Bool) : Nat := if u then 134 else if b then 136 else 132

variable {x s : Tape} {n i : Nat} {b p : Bool}

theorem one (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead b))
    (d : drop x n=Rec.concat (word p) 713 s) :
    Primed x (n+713) pulse (15*(i+gain p b)) (Turn.lead b) ∧
    drop x (n+713)=s := by
  obtain ⟨w,e⟩ := Stage.unpack d
  refine ⟨?_,e⟩
  cases p <;> cases b
  · exact MinusLow.active hn h w
  · exact MinusHigh.active hn h w
  · exact PlusLow.active hn h w
  · exact PlusHigh.active hn h w

theorem four (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead b))
    (d : drop x n=group p s) :
    Primed x (n+2852) pulse (15*(i+rate p b)) (Turn.lead b) ∧ drop x (n+2852)=s := by
  unfold group at d
  obtain ⟨a,d⟩ := one hn h d
  obtain ⟨a,d⟩ := one (p:=false) (by omega) a d
  obtain ⟨a,d⟩ := one (by omega) a d
  obtain ⟨a,d⟩ := one (p:=false) (by omega) a d
  have z : i+gain p b+gain false b+gain p b+gain false b=i+rate p b := by
    cases p <;> cases b <;> rfl
  rw [z] at a
  exact ⟨a,d⟩

def tail := Stage.periodic 713 minus
def stock : Nat → Tape
  | 0 => tail
  | k+1 => group true (stock k)

theorem cyclic (k : Nat) : stock k=group (k != 0) (stock (k-1)) := by
  cases k with
  | zero => exact (Stage.fixed (l:=713) minus 4).symm
  | succ k => rfl

def count (b : Bool) (k j : Nat) :=
  134*min k j + (if b then 136 else 132)*(j-k)

theorem plusGroup (b : Bool) (k j : Nat) :
    count b k (j+1)=count b k j+rate (k-j != 0) b := by
  by_cases u : j<k
  · rw [bne_iff_ne.mpr (show k-j≠0 by omega)]
    cases b <;> simp [count,rate] <;> omega
  rw [show k-j=0 by omega]
  cases b <;> simp [count,rate] <;> omega

theorem run (hn : 2≤n) (h : Primed x n pulse (15*i) (Turn.lead b))
    {k : Nat} (d : drop x n=stock k) (j : Nat) :
    Primed x (n+2852*j) pulse (15*(i+count b k j)) (Turn.lead b) ∧
    drop x (n+2852*j)=stock (k-j) := by
  induction j with
  | zero =>
    have z : count b k 0=0 := by simp [count]
    rw [z,Nat.add_zero]
    exact ⟨h,d⟩
  | succ j ih =>
    have z := four (by omega) ih.1 (ih.2.trans (cyclic _))
    rw [Nat.mul_succ,←Nat.add_assoc,plusGroup,←Nat.add_assoc i,
      show k-(j+1)=k-j-1 by omega]
    exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
