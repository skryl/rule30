import Rule30.CompassQueueFlareBack

/-! Each tick of preparation shifts the destination contact 104
sites to the right. The fixed low contact is already armed at
installation. It stays silent for the whole prefix, whatever the
future response of the upper contact. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Back
open Center.Reverse (word)

variable {x : Row} {r : Int} {t : Nat}

def ahead (t : Nat) := site (8*t)

theorem wall (b : Base x (ahead t) 47) (e : ∀ i≥r, x i=false) {u : Nat} (a : u≤t) :
    Base (run (prepare x r t) u) (ahead t-32*↑(t-u:Nat)) (47-71*↑(t-u:Nat)) := by
  apply past
  rw [←run_add,Nat.add_sub_of_le a,(earlier e t).1]
  exact b

theorem lowSide (b : Base x (ahead t) 47) (e : ∀ i≥r, x i=false) (i : Int)
    (a : i<site 0) : prepare x r t i=bit (47+(i-site 0)) := by
  have h := wall b e (Nat.zero_le t)
  rw [show prepare x r t i=bit (47-71*↑(t-0:Nat)+(i-(ahead t-32*↑(t-0:Nat))))
    from h i (by unfold ahead site at *;omega)]
  exact same (by unfold ahead site;omega)

theorem armed (b : Armed x (ahead t)) (e : ∀ i≥r, x i=false) :
    Armed (prepare x r t) (site 0) := by
  cases t with
  | zero => exact b
  | succ t =>
    refine ⟨lowSide b.1 e,?_⟩
    have h := wall b.1 e (Nat.zero_le (t+1))
    have u (i : Int) (hi : i<site 0+4) : prepare x r (t+1) i=bit (47+(i-site 0)) := by
      apply Eq.trans (h i (by unfold ahead site at *;omega))
      exact same (by unfold ahead site;omega)
    rw [word,u _ (by omega),word,u _ (by omega),word,u _ (by omega),word,u _ (by omega),word]
    decide

theorem quiet (b : Base x (ahead t) 47) (e : ∀ i≥r, x i=false)
    (u : Nat) (a : u<t) : ¬lit (run (prepare x r t) u) :=
  (wall b e (Nat.le_of_lt a)).quiet (by unfold ahead site;omega) (by unfold ahead site;omega)

theorem eventual (b : Base x (ahead t) 47) (e : ∀ i≥r, x i=false) :
    rings (prepare x r t) ↔ rings x := by
  constructor
  · rintro ⟨u,h⟩
    by_cases a : u<t
    · exact False.elim (quiet b e _ a h)
    rw [show u=t+(u-t) by omega,run_add,(earlier e t).1] at h
    exact ⟨_,h⟩
  rintro ⟨u,h⟩
  exact ⟨t+u,by rw [run_add,(earlier e t).1];exact h⟩

theorem shifted (b : Base x (ahead t) 47) (e : ∀ i≥r, x i=false)
    {u : Nat} (a : first x u) : first (prepare x r t) (t+u) :=
  first.shift (by rw [(earlier e t).1];exact a) (quiet b e)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Back
