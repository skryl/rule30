import Rule30.DoubleRelayBobbinTrackLatchOrderTrain

/-! Every high in the modified table is followed by at least five
lows. Hence two pending highs require at least twelve positions. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Order
open HiddenTile.Ivy
open Fifo (Word line config)
open Shape (highs highs_add)
set_option Elab.async false

inductive Guard : Word → Prop
  | nil : Guard []
  | low {u} : Guard u → Guard (false::u)
  | high {u} : Guard u → Guard (true::false::false::false::false::false::u)

theorem Guard.add {u v : Word} (a : Guard u) (b : Guard v) : Guard (u++v) := by
  induction a with
  | nil => exact b
  | low _ ih => exact .low ih
  | high _ ih => exact .high ih

theorem Guard.join (f : Bool → Word) (h : ∀x,Guard (f x)) (u : Word) : Guard (u.flatMap f) := by
  induction u with
  | nil => exact .nil
  | cons b u ih => exact (h b).add ih

theorem Guard.enough {u : Word} (h : Guard u) : 6*highs u≤u.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | @low u _ ih =>
    rw [show highs (false::u)=highs [false]+highs u from highs_add [false] u,
      show highs [false]=0 from rfl,List.length_cons]
    omega
  | @high u _ ih =>
    let a : Word := [true,false,false,false,false,false]
    change 6*highs (a++u)≤(a++u).length
    rw [highs_add,List.length_append,show a.length=6 from rfl,show highs a=1 from rfl]
    omega

theorem guard (P : Word) (i : Fin (table P).size) : Guard ((table P).rules i) := by
  have h : (table P).rules i ∈ List.ofFn (table P).rules := List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [rules] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  have s : Guard suffix := by unfold suffix;repeat constructor
  have long (w : Word) : ∃v,w.flatMap Shape.bit ++ suffix=false::false::v ∧ Guard v := by
    induction w with
    | nil =>
      refine ⟨suffix.drop 2,rfl,?_⟩
      unfold suffix
      repeat constructor
    | cons x w ih =>
      obtain ⟨v,g,d⟩ := ih
      rw [List.flatMap_cons,List.append_assoc,g]
      cases x
      · refine ⟨true::false::false::false::false::false::false::false::v,rfl,?_⟩
        exact .high (.low (.low d))
      · refine ⟨false::true::false::false::false::false::false::false::v,rfl,?_⟩
        exact .low (.high (.low d))
  have b : Guard (P.flatMap Shape.bit ++ suffix) := by
    obtain ⟨v,g,d⟩ := long P
    rw [g]
    exact .low (.low d)
  rcases h with h|h|h|h|h|h|h|h <;> rw [h]
  all_goals first | exact s | exact b | repeat constructor

theorem guarded (P v : Word) (i : Nat) : Guard (line (table P) (Weave.input v) i) := by
  induction i with
  | zero =>
    apply Guard.join Weave.letter _ v
    intro b
    cases b <;> unfold Weave.letter <;> repeat constructor
  | succ i ih =>
    rw [Fifo.tick]
    generalize line (table P) (Weave.input v) i=u at *
    cases ih with
    | nil => exact .nil
    | low h => exact h
    | high h =>
      exact .low (.low (.low (.low (.low (h.add (guard P _))))))

theorem after (P v : Word) (j : Nat) (e : High (initial P v) j) :
    factor (iterateSource CTS.next (initial P v) (j+1))=3 := by
  have g := guarded P v j
  change (line (table P) (Weave.input v) j).head?=some true at e
  rw [factor]
  change (if (line (table P) (Weave.input v) (j+1)).headD false then _ else 3)=3
  rw [Fifo.tick]
  generalize line (table P) (Weave.input v) j=u at *
  cases g with
  | nil => contradiction
  | low h => simp at e
  | high h => rfl

end Rule30.DoubleRelay.Bobbin.Track.Latch.Order
