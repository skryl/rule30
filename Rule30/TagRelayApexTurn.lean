import Rule30.TagRelayApexLand

/-! Phase arithmetic and timing for returns with any number of
extra western spins. Lists are in chronological order. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble)

def distance (k : Nat) := 1291+7*k
def period (k : Nat) := 16692+86*k

def turn (k : Nat) (i : Nibble) : Nibble :=
  ⟨((arrive i).val+k)%16,by omega⟩

def action (ks : List Nat) (i : Nibble) := ks.foldl (fun s k => turn k s) i
def duration (ks : List Nat) := (ks.map period).sum

theorem turn_zero (i : Nibble) : turn 0 i=arrive i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (arrive i).isLt

theorem turn_injective (k : Nat) (i j : Nibble) : turn k i=turn k j ↔ i=j := by
  constructor
  · intro h
    apply (arrive_injective i j).mp
    apply Fin.ext
    have q := congrArg Fin.val h
    simp only [turn] at q
    have a := (arrive i).isLt
    have b := (arrive j).isLt
    omega
  rintro rfl
  rfl

theorem action_append (u v : List Nat) (i : Nibble) :
    action (u++v) i=action v (action u i) := by
  simp [action,List.foldl_append]

theorem action_injective (ks : List Nat) (i j : Nibble) :
    action ks i=action ks j ↔ i=j := by
  induction ks generalizing i j with
  | nil => rfl
  | cons k ks ih => exact (ih _ _).trans (turn_injective k i j)

theorem duration_append (u v : List Nat) : duration (u++v)=duration u+duration v := by
  induction u with
  | nil => simp [duration]
  | cons k u ih =>
    rw [List.cons_append,show ∀v, duration (k::v)=period k+duration v by simp [duration],ih]
    simp [duration,Nat.add_assoc]

theorem duration_cons (k : Nat) (ks : List Nat) :
    duration (k::ks)=period k+duration ks := by simp [duration]

theorem duration_eq (ks : List Nat) :
    duration ks=16692*ks.length+86*ks.sum := by
  induction ks with
  | nil => simp [duration]
  | cons k ks ih =>
    rw [duration_cons,ih,List.length_cons,List.sum_cons,period]
    omega

end Rule30.TagRelay.Apex
