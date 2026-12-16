import Rule30.DoubleRelayBobbinTrackSwitchbackLoop

/-! A live bit can lengthen or shorten the next physical return.
Mode false adds a quiet turn after each high. Mode true reports both
answers by their dates, with a longer return on a low. -/
namespace Rule30.TrackChime.Switchback
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
variable {l h : State} {x y : Row}

def low (both : Bool) : State := if both then .ring else .ask
def high (both : Bool) : State := if both then .ask else .quiet
def gap (both b : Bool) := if b=both then 86832 else 130248
def result (both b : Bool) (t : Nat) : Prop :=
  (b=true ∧ t=46099) ∨ (both=true ∧ b=false ∧ t=89515)
def clock (both : Bool) (x : Row) : Nat → Nat
  | 0 => 0
  | n+1 => let t := clock both x n; t+gap both (run x t 224)

variable {both : Bool}

theorem bounds (r b : Bool) : 86832≤gap r b ∧ gap r b≤130248 := by decide +revert

theorem resume (a : Open (low both) (high both) x) :
    Open (low both) (high both) (run x (gap both (x 224))) := by
  by_cases e : x 224=both
  · rw [gap,if_pos e]; apply back a; rw [e]; cases both <;> rfl
  rw [gap,if_neg e]
  have q := turn (outgoing a)
  have m : ∀r b : Bool,b≠r → ∀v : Bool,
      next (low r) (high r) (branch (low r) (high r) b) v=.ask := by decide +kernel
  rw [m _ _ e] at q
  have d := exposed q
  rw [←run_add,←run_add] at d
  exact d

theorem window (a : Open (low both) (high both) x) (dense : Bool)
    {t : Nat} (u : t<132931) : mark dense x t ↔ result both (x 224) t := by
  have z : ∀b : Bool,answer b=.ring ↔ b=true := by decide +kernel
  have q : ∀r b v : Bool,next (low r) (high r) (answer b) v=.ring ↔
      r=true ∧ b=false := by decide +kernel
  rw [reports a]
  constructor
  · rintro ⟨n,e,g⟩
    have d : n=0 ∨ n=1 := by omega
    rcases d with rfl|rfl
    · exact Or.inl ⟨(z _).mp g,by omega⟩
    rw [reg,reg,q] at g
    exact Or.inr ⟨g.1,g.2,by omega⟩
  rintro (⟨b,rfl⟩|⟨f,b,rfl⟩)
  · exact ⟨0,rfl,(z _).mpr b⟩
  exact ⟨1,rfl,(q _ _ _).mpr ⟨f,b⟩⟩

theorem question (a : Open (low both) (high both) x) (n : Nat) :
    Open (low both) (high both) (run x (clock both x n)) := by
  induction n with
  | zero => exact a
  | succ n ih => rw [clock,run_add]; exact resume ih

theorem restore (a : Open (low both) (high both) x) (n : Nat) (j : Int) (l : j<224) :
    run x (clock both x n) j=x j := shared (question a n) a l

theorem separation (both : Bool) (x : Row) (n : Nat) :
    clock both x n+86832≤clock both x (n+1) ∧ clock both x (n+1)≤clock both x n+130248 := by
  have p := bounds both (run x (clock both x n) 224)
  rw [clock]
  omega

theorem cover (both : Bool) (x : Row) (t : Nat) :
    ∃n,clock both x n≤t ∧ t<clock both x (n+1) := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,by have p := separation both x 0;omega⟩
  | succ t ih =>
    obtain ⟨n,l,h⟩ := ih
    by_cases s : t+1<clock both x (n+1)
    · exact ⟨n,by omega,s⟩
    have p := separation both x (n+1)
    exact ⟨n+1,by omega,by omega⟩

theorem receive (a : Open (low both) (high both) x) (dense : Bool) (t : Nat) :
    mark dense x t ↔ ∃n,
      (run x (clock both x n) 224=true ∧ t=clock both x n+46099) ∨
      (both=true ∧ run x (clock both x n) 224=false ∧ t=clock both x n+89515) := by
  constructor
  · intro g
    obtain ⟨n,l,h⟩ := cover both x t
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    have p := separation both x n
    rw [mark,Beacon.Long.shift] at g
    rcases (window (question a n) dense (by omega : r<132931)).mp g with
      ⟨b,rfl⟩|⟨f,b,rfl⟩
    · exact ⟨n,Or.inl ⟨b,rfl⟩⟩
    exact ⟨n,Or.inr ⟨f,b,rfl⟩⟩
  rintro ⟨n,⟨b,rfl⟩|⟨f,b,rfl⟩⟩
  · rw [mark,Beacon.Long.shift]
    exact (window (question a n) dense (by decide : 46099<132931)).mpr (Or.inl ⟨b,rfl⟩)
  rw [mark,Beacon.Long.shift]
  exact (window (question a n) dense (by decide : 89515<132931)).mpr (Or.inr ⟨f,b,rfl⟩)

end Rule30.TrackChime.Switchback
