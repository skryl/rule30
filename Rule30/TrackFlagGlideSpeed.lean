import Rule30.TrackFlagGlideLag

/-! Exactly the appointments take one step west. Every other
movement is a stop, a single step east or a double step east. -/
namespace Rule30.TrackFlag.Glide
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial
set_option Elab.async false
set_option maxHeartbeats 2200000

variable {p : CTS.Program} {e s d r k t : Nat}

theorem Event.zeroTag (h : Event p e s d) : d=0 ↔ s/P p%3=0 := by
  cases h with
  | reset z => rw [Nat.mul_div_cancel_left _ (pos p),zero]
  | photo z i a g =>
    rw [Nat.mul_div_cancel_left _ (pos p)]
    have m : day p z i a%3=if a then 2 else 1 := signs ..
    cases a <;> simp at m ⊢ <;> omega

theorem separate (h : Event p e s d) (v : Event p e r k) (l : s<r) : s+9≤r := by
  obtain ⟨a,rfl⟩ := h.strobe
  obtain ⟨b,rfl⟩ := v.strobe
  have m : a<b := Nat.lt_of_not_ge (fun y => Nat.not_le_of_lt l (Nat.mul_le_mul_left _ y))
  have w := Nat.mul_le_mul_left (P p) m
  change P p*(a+1)≤_ at w
  rw [Nat.mul_succ] at w
  have := wide p
  omega

theorem Event.envelope (h : Event p e s d) (v : Event p e r k) :
    excursion r k s≤d+2 ∧ excursion r k (s-1)≤d := by
  have y := h.label
  have z := v.label
  have w := h.positive
  rcases Nat.lt_trichotomy s r with g|g|g
  · have := separate h v g
    unfold excursion
    split <;> split <;> omega
  · subst r
    have b := h.zeroTag
    have c := v.zeroTag
    unfold excursion
    split <;> split <;> omega
  have := separate v h g
  unfold excursion
  split <;> split <;> omega

theorem Event.center (h : Event p e s d) : lag p s=d+2 ∧ lag p (s-1)=d := by
  have w := h.positive
  constructor
  · have y := h.below s
    rw [excursion,if_neg (by omega),Nat.sub_self,Nat.sub_zero] at y
    obtain ⟨r,k,v,f⟩ := witness (show 0<lag p s by omega)
    rw [h.here] at v
    have := (h.envelope v).1
    omega
  have y := h.below (s-1)
  rw [excursion,if_pos (by omega),Nat.sub_self,Nat.sub_zero] at y
  by_cases z : 0<lag p (s-1)
  · obtain ⟨r,k,v,f⟩ := witness z
    have a := (v.cover (t:=s-1) (by omega)).2
    rw [Nat.sub_add_cancel w,h.here] at a
    rw [←a] at v
    have := (h.envelope v).2
    omega
  omega

theorem Event.dip (h : Event p e s d) :
    path p s=(panel p).source+↑s-↑d ∧ path p (s-1)=path p s+1 := by
  have w := h.positive
  unfold path
  rw [h.center.1,h.center.2]
  omega

theorem smooth (h : ¬∃e d,Event p e (t+1) d) :
    lag p (t+1)≤lag p t+1 ∧ lag p t≤lag p (t+1)+1 := by
  constructor
  · by_cases a : 0<lag p (t+1)
    · obtain ⟨s,d,v,f⟩ := witness a
      have w : s≠t+1 := by rintro rfl;exact h ⟨_,_,v⟩
      have b := v.below t
      rw [f]
      unfold excursion at *
      split at b <;> split <;> omega
    omega
  by_cases a : 0<lag p t
  · obtain ⟨s,d,v,f⟩ := witness a
    have b := v.below (t+1)
    rw [f]
    unfold excursion at *
    split at b <;> split <;> omega
  omega

theorem move (p : CTS.Program) (t : Nat) :
    path p (t+1)=path p t-1 ∨
      path p (t+1)=path p t ∨ path p (t+1)=path p t+1 ∨ path p (t+1)=path p t+2 := by
  by_cases e : ∃e d,Event p e (t+1) d
  · obtain ⟨_,_,r⟩ := e
    have q := r.dip.2
    rw [Nat.add_sub_cancel] at q
    omega
  have := smooth e
  unfold path
  omega

end Rule30.TrackFlag.Glide
