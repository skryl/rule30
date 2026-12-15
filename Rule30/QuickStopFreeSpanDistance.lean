import Rule30.QuickStopFreeSpanBit

/-! The range is infinite exactly when one initial cell arbitrarily far away can decide the alarm. -/
namespace Rule30.Quick.Stop.Free.Port.Span

variable {x y z : Row} {n m t i j k : Nat}

theorem late (a : Primed x) (s : Queue.Stable x) (b : Primed y) (r : Ring y)
    (p : Prefix x y (radius (n+1))) : ∃j,n+1<j ∧ Fast y j := by
  obtain ⟨t,h⟩ := r
  obtain ⟨j,g,_⟩ := (b.exact.2.2.2 _).mp h
  have l : radius (n+1)<Lead.date y j := by
    apply Nat.lt_of_not_ge
    intro u
    have q := (quiet_iff a).mp ((silent a).mpr s)
    have w := (Lead.word b g).1.1
    rw [←p.warning u,(Lead.quiet a q _).2] at w
    contradiction
  unfold radius at l
  have f := Lead.timing b g
  exact ⟨_,by omega,speedy b g (by omega)⟩

theorem bit_iff : Unlimited ↔ ∀n,At n := by
  constructor
  · intro h
    obtain ⟨_,b⟩ := equivalent.mp h
    exact b.bit
  intro h n
  obtain ⟨x,y,i,a,b,l,d,_,s,r⟩ := h (radius (n+1))
  obtain ⟨j,g,f⟩ := late a s b r (n:=n) (fun u m => d u (by omega))
  exact ⟨_,f.advance (by omega)⟩


theorem Prefix.ringAt (p : Prefix x y n) (a : Primed x) (b : Primed y)
    (l : t≤n+27) (r : reports x t) : reports y t := by
  obtain ⟨u,g,d⟩ := (Lead.detector a t).mp r
  have e : u≤n := by unfold Lead.forecast at d;split at d <;> omega
  have z : run x u 20=run y u 20 := by
    apply light_cone
    intro i _ m
    exact p i (by omega)
  refine (Lead.detector b t).mpr ⟨u,⟨?_,?_⟩,?_⟩
  · rw [←p.warning e,g.1]
  · intro i h
    rw [←p.warning (by omega : i≤n),g.2 _ h]
  rw [d,Lead.forecast,Lead.forecast,z]

def Window (n : Nat) := ∀x y,Primed x → Primed y → Prefix x y n →
    ∀t,reports x t ↔ reports y t

theorem cutoff (e : ¬∃x,Fast x k) :
    (∀x,Primed x → ∀t,reports x t → t<due k) ∧ Window (radius k) := by
  have v (x : Row) (a : Primed x) (t : Nat) (r : reports x t) : t<due k := by
    obtain ⟨i,m,g⟩ := (exact t).mp ⟨x,a,r⟩
    have b : i<k := Nat.lt_of_not_ge (fun l => e (noGaps l g))
    unfold due at *
    omega

  exact ⟨v,fun x y a b p t =>
    ⟨fun r => p.ringAt a b (Nat.le_of_lt (v x a t r)) r,
     fun r => p.symm.ringAt b a (Nat.le_of_lt (v y b t r)) r⟩⟩

theorem window_iff : (∃n,Window n) ↔ ¬Unlimited := by
  constructor
  · rintro ⟨n,w⟩ u
    obtain ⟨x,y,i,a,b,l,d,_,s,t,r⟩ := bit_iff.mp u n
    have p : Prefix x y n := fun j e => d _ (by omega)
    exact (silent a).mpr s ⟨_,(w x y a b p t).mpr r⟩
  intro h
  obtain ⟨k,g⟩ := Classical.not_forall.mp h
  exact ⟨_,(cutoff g).2⟩

end Rule30.Quick.Stop.Free.Port.Span
