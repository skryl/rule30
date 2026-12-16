import Rule30.CopperGuardBeaconSupport

/-!
In every active group of 24 commands only slot 12 can be high.
Slot 12 is exactly the original data bit. Slot 0 can be high
on a final empty tape. The other 22 cannot be high.
-/
namespace Rule30.Copper.GuardBeacon
open Rotor.Front.Pair.Compass
open CTS (Program)
open Pulse (Word)
open Queue.Flare.Focus.Path (live state plus)
open GuardSentinel (input socket key packed content)

theorem packet (b : Bool) (v : Word) (r : Nat) (h : r<24) :
    r<(packed (b::v)).length ∧ ((packed (b::v))[r]?).getD true=(if r=12 then b else false) := by
  have a : packed (b::v)=packed [b]++packed v := by
    change GuardFork.encode (GuardSentinel.guard ([b]++v))=_
    rw [GuardSentinel.append,GuardFork.append]
    rfl
  have z : r<(packed [b]).length := h
  have f : ∀ x : Bool, ∀ i : Fin 24,
      ((packed [x])[i.val]?).getD true=(if i.val=12 then x else false) := by decide +kernel
  rw [a,List.length_append,List.getElem?_append_left z]
  exact ⟨by omega,f b ⟨r,h⟩⟩

variable (p : Program) (w : Word)

theorem dataBit (i r : Nat) (h : r<24) {b : Bool} {v : Word}
    (a : (state p w i).tape=b::v) :
    (state (socket p w).prog (input p w) (key p w i+r)).tape.headD true=
      (if r=12 then b else false) := by
  have l := (content p w i).trans (congrArg packed a)
  have e : state (socket p w).prog (input p w) (key p w i+r)=
      Siren.after (state (socket p w).prog (input p w) (key p w i)) r := plus ..
  rw [e,oldest _ _ (by rw [l];exact (packet b v r h).1),l]
  exact (packet b v r h).2

theorem rawSlot {i r u : Nat} (a : Visit p w (key p w i+r) u) (h : r<24)
    {b : Bool} {v : Word} (e : (state p w i).tape=b::v) :
    high p w (key p w i+r) u ↔ r=12 ∧ b=true := by
  change GuardSentinel.film p w u ((board p w).tap (key p w i+r+1))=true ↔ _
  rw [(physical p w a).2.1,dataBit p w i r h e]
  split <;> rename_i q <;> simp [q]

theorem later {k u : Nat} (a : Visit p w k u) (h : key p w 0≤k) (e : high p w k u) :
    k%24=6 ∨ k%24=18 := by
  let i := (k-key p w 0)/24
  have z := keyLaw p w i
  have d : key p w i≤k ∧ k<key p w i+24 := by unfold i at *;omega
  rcases Nat.eq_or_lt_of_le d.1 with g|g
  · exact Or.inl (g ▸ z.2)
  have b := (authentic p w a).1 _ g
  have f : (state p w i).tape≠[] := by
    intro n
    apply b
    change (state (socket p w).prog (input p w) (key p w i)).tape=[]
    rw [content,n];rfl
  obtain ⟨c,v,l⟩ : ∃ c v,(state p w i).tape=c::v := by
    cases s : (state p w i).tape
    · contradiction
    exact ⟨_,_,rfl⟩
  let r := k-key p w i
  have t : k=key p w i+r := by unfold r;omega
  rw [t] at a e
  have q := ((rawSlot p w a (by unfold r;omega) l).mp e).1
  exact Or.inr (by omega)

end Rule30.Copper.GuardBeacon
