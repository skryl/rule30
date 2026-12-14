import Rule30.CompassToggle
import Rule30.CompassReplay

/-!
The first differing command leaves a moving discrepancy. Its
address depends only on the pass index and the first differing
field. Later commands need not be equal. This holds even after
the detector has fallen silent.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write

def field (p q : Command) : Int := if p.replace=q.replace then -657 else -656

variable {p q : Program} {x y : Row} {w n : Nat}

theorem At.distinct (a : At p w n x) (b : At q w n y)
    (same : ∀ k<n, p k=q k) (diff : p n≠q n) :
    Rightmost (epoch x n) (epoch y n) (field (p n) (q n)) := by
  obtain ⟨⟨u,s⟩,f⟩ := a
  obtain ⟨⟨v,t⟩,g⟩ := b
  rw [history_same _ same] at f
  have right (j : Int) (hi : -656<j) : epoch x n j=epoch y n j := by
    rw [s.same _ (by omega),t.same _ (by omega),twin,twin]
    split
    · rfl
    rw [show j=0+↑j.toNat by omega,f,g]
  unfold field
  split
  · rename_i e
    have neq : (p n).datum≠(q n).datum := by
      intro h
      apply diff
      change (Command.mk (p n).replace (p n).datum)=Command.mk (q n).replace (q n).datum
      rw [h,e]
    refine ⟨?_,fun j hj => ?_⟩
    · rw [s.raw.2,t.raw.2]
      simpa using neq
    by_cases lo : j= -656
    · rw [lo,s.raw.1,t.raw.1,e]
    exact right _ (by omega)
  rename_i e
  refine ⟨?_,right⟩
  rw [s.raw.1,t.raw.1]
  simpa using e

theorem At.permanent (a : At p w n x) (b : At q w n y)
    (same : ∀ k<n, p k=q k) (diff : p n≠q n) (t : Nat) :
    Rightmost (run x (2634*n+t)) (run y (2634*n+t)) (field (p n) (q n)+t) := by
  rw [run_add,run_add]
  exact (a.distinct b same diff).after t

theorem At.location (a : At p w n x) (b : At q w n y)
    (same : ∀ k<n, p k=q k) (diff : p n≠q n) (age : Nat) :
    Rightmost (epoch x (n+1+age)) (epoch y (n+1+age))
        (Archive.address age+if (p n).replace=(q n).replace then 0 else (1:Int)) := by
  have h := a.permanent b same diff (2634+2634*age)
  rw [show 2634*n+(2634+2634*age)=2634*(n+1+age) by omega,field] at h
  rw [epoch,epoch,show (↑(Archive.address age):Int)+
      (if (p n).replace=(q n).replace then 0 else 1)=
      (if (p n).replace=(q n).replace then -657 else -656)+↑(2634+2634*age:Nat)
      by unfold Archive.address;split <;> omega]
  exact h

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
