import Rule30.BobbinRelayLatch

/-! Infinite return instructions. An eventually constant sequence
of stages needs only an eventually periodic command stream. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Latch
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Serial (Codebook segment)
set_option Elab.async false

variable {j k n : Nat} {s : Script}

def feed (s : Script) : Feed := fun k => ((stages s (k+1))[k]?).getD id
def eternal (v : List Batch) (z : Batch) : Script := fun j => v[j]?.getD z
def alarm (s : Script) (b : Bool) (t : Nat) :=
  ∃j,t=anchor (elapsed s (j+1)) ∧ hit s b (j+1)=true

theorem more (s : Script) (j : Nat) :
    elapsed s (j+1)=elapsed s j+(stage (s j)).length := List.length_append

theorem long (v : Batch) : 4≤(stage v).length := by
  simp only [stage,tail,List.length_cons,List.length_append,List.length_nil]
  omega

theorem grows (s : Script) (j : Nat) : elapsed s j<elapsed s (j+1) := by
  rw [more]
  have := long (s j)
  omega

theorem lower (s : Script) (j : Nat) : j≤elapsed s j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih => exact Nat.lt_of_le_of_lt ih (grows s j)

theorem monotone (s : Script) (a : j≤n) : elapsed s j≤elapsed s n := by
  induction a with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (grows ..))

theorem spare (s : Script) (a : j≤n) : ∃c, stages s n=stages s j++c := by
  induction a with
  | refl => exact ⟨[],(List.append_nil _).symm⟩
  | step _ ih =>
    obtain ⟨c,g⟩ := ih
    exact ⟨c++_,by rw [stages,g,List.append_assoc]⟩

theorem early (s : Script) (l : k<elapsed s j) : (stages s j)[k]?=some (feed s k) := by
  have h : k<(stages s (k+1)).length := lower s (k+1)
  have e : (stages s j)[k]?=(stages s (k+1))[k]? := by
    rcases Nat.le_total j (k+1) with u|u
    · obtain ⟨v,a⟩ := spare s u
      rw [a,List.getElem?_append_left l]
    obtain ⟨v,a⟩ := spare s u
    rw [a,List.getElem?_append_left h]
  rw [e,feed,List.getElem?_eq_getElem h];rfl

theorem item (f : Feed) (i j n : Nat) (l : j<n) :
    (segment f i n)[j]?=some (f (i+j)) := by
  induction n generalizing i j with
  | zero => contradiction
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [segment,List.getElem?_cons_succ,ih _ _ (by omega),show i+1+j=i+(j+1) by omega]

theorem segment_eq (s : Script) (j : Nat) :
    segment (feed s) 0 (elapsed s j)=stages s j := by
  apply List.ext_getElem?
  intro k
  by_cases l : k<elapsed s j
  · rw [item _ _ _ _ l,Nat.zero_add,early _ l]
  rw [List.getElem?_eq_none (by rw [segment.length];omega),List.getElem?_eq_none
    (Nat.le_of_not_lt l)]

theorem state_eq (s : Script) (b : Bool) (l : k≤elapsed s j) :
    state (feed s) 0 (seat b false) k=Serial.value (stages s j) (seat b false) k := by
  rw [←segment.value _ _ l,segment_eq]

theorem atStage (s : Script) (b : Bool) (j : Nat) :
    state (feed s) 0 (seat b false) (elapsed s j)=seat b (hit s b j) := by
  rw [state_eq s b (Nat.le_refl _),elapsed,Counter.complete,done]

theorem which (s : Script) (k : Nat) : ∃j,elapsed s j≤k ∧ k<elapsed s (j+1) := by
  have e (n : Nat) (l : k<elapsed s (n+1)) : ∃j,elapsed s j≤k ∧ k<elapsed s (j+1) := by
    induction n with
    | zero => exact ⟨0,Nat.zero_le _,l⟩
    | succ n ih =>
      by_cases g : elapsed s (n+1)≤k
      · exact ⟨_,g,l⟩
      exact ih (by omega)
  exact e k (lower _ _)

theorem lookup (s : Script) (a : elapsed s j≤k) (l : k<elapsed s (j+1)) :
    some (feed s k)=(stage (s j))[k-elapsed s j]? := by
  rw [←early s l,stages,List.getElem?_append_right a];rfl

theorem periodic (v : List Batch) (z : Batch) :
    Repeats (feed (eternal v z)) (elapsed (eternal v z) v.length) (stage z).length := by
  have g := long z
  refine ⟨by omega,?_⟩
  intro k l
  let s := eternal v z
  obtain ⟨j,a,u⟩ := which s k
  have n : v.length≤j := by
    apply Decidable.byContradiction;intro r
    exact Nat.not_lt_of_le (Nat.le_trans (monotone s (show j+1≤v.length by omega)) l) u
  have tail (i : Nat) (e : v.length≤i) : s i=z := by
    rw [show s=eternal v z from rfl,eternal,List.getElem?_eq_none e];rfl
  have q := tail j n
  have r := tail (j+1) (by omega)
  have t := more s j
  have d := more s (j+1)
  rw [q] at t
  rw [r] at d
  change feed s _=feed s _
  apply Option.some.inj
  rw [lookup s (j:=j+1) (by omega) (by omega),lookup s a u,q,r]
  congr 1
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Latch
