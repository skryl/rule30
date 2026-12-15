import Rule30.DoubleTapePentParcelPath

/-!
One live literal edit never creates or suppresses a return on any
channel, even between the edited tick and the next pass boundary.
At every actual return its label changes exactly when the entering
packet at the edit differs from 4.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel
open Flash (alarm)
set_option Elab.async false

variable {v : Words} {s : State} {u w : List Bool} {b : Bool} {j k i m : Nat}

private theorem ordered (v : Words) (l : j≤k) :
    Stream.clock (plan v) j≤Stream.clock (plan v) k := by
  have e := Stream.later (plan v) j (k-j)
  rw [Nat.add_sub_of_le l] at e
  omega

private theorem current_or_later (a : Stream.clock (plan v) j≤Tempo.center (plan v) k+4379) :
    j≤k := by
  by_cases z : j≤k
  · exact z
  have e := ordered v (show k+1≤j by omega)
  rw [Stream.clock,Loop.period] at e
  unfold Tempo.center Tempo.stamp Flash.elapsed at a
  omega

private theorem after (e : payload v j=u++b::w) (l : j≤k) :
    onset v j u.length≤Tempo.stamp (plan v) k := by
  by_cases z : j=k
  · subst k;exact (after_onset e).1
  have a := ordered v (show j+1≤k by omega)
  exact Nat.le_trans (after_onset e).2 (Nat.le_trans a (Nat.le_add_right _ _))

theorem coupled (e : payload v j=u++b::w) (s : State) (l : m≤40) (t : Nat) :
    ∃ (q r : State) (active : Prop),
      (∀ a,(alarm m a).fires (run (input v s) (onset v j u.length+t)) ↔ active ∧ q=a) ∧
      (∀ a,(alarm m a).fires (run (changed v s j u.length) t) ↔ active ∧ r=a) ∧
      (r=q ↔ before v s j u=4) := by
  let p := plan v
  let start := onset v j u.length
  obtain ⟨n,lo,hi,_⟩ := (mixed v).nearby (m:=m) l (start+t)
  have g : j≤n := current_or_later (v:=v) (j:=j) (k:=n) (by unfold start onset at hi;omega)
  obtain ⟨r,a,_,d⟩ := path e s g
  have h := Tempo.mark p s n
  have z : start≤Tempo.stamp p n := after e g
  change Flash.Seen (p n).device.cost (run (changed v s j u.length) (Tempo.stamp p n-start)) r at a
  change Tempo.stamp p n+6*(p n).device.cost≤start+t+6*m+4379 at lo
  change start+t+6*m≤Tempo.stamp p n+6*(p n).device.cost+4379 at hi
  have cost : (p n).device.cost≤40 := mixed v n
  by_cases c : (p n).device.cost=m
  · subst m
    refine ⟨_,_,start+t=Tempo.stamp p n,?_,?_,d⟩
    · intro y
      exact h.window (by omega) (by omega)
    intro y
    rw [a.window (by omega) (by omega)]
    change (t=Tempo.stamp p n-start ∧ r=y) ↔ _
    apply and_congr _ Iff.rfl
    omega
  refine ⟨_,_,False,?_,?_,d⟩
  · intro y
    exact iff_of_false (Tempo.quiet h cost l c (by omega) (by omega)) (fun g => g.1)
  intro y
  exact iff_of_false (Tempo.quiet a cost l c (by omega) (by omega)) (fun g => g.1)

theorem live_report (e : payload v j=u++b::w) (s q : State) (l : m≤40) (t : Nat)
    (h : (alarm m q).fires (run (input v s) (onset v j u.length+t))) :
    (alarm m q).fires (run (changed v s j u.length) t) ↔ before v s j u=4 := by
  obtain ⟨_,_,_,a,c,d⟩ := coupled e s l t
  obtain ⟨f,rfl⟩ := (a q).mp h
  rw [c,and_iff_right f,d]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel
