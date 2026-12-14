import Rule30.CompassClock

/-!
A single stationary detector reports exactly the live one bits.
There is no timing check in its definition.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake

variable {x : Row} {s t : Nat}

theorem apart (a : Phase (run x s)) (b : Phase (run x t))
    (lo : s≤t) (hi : t≤s+1317) : t=s := by
  by_cases eq : t=s
  · exact eq
  apply (a.unique (t-s) (by omega) (by omega)).elim
  rw [← run_add,Nat.add_sub_of_le lo]
  exact b

theorem Live.phase_iff (h : Live x) (t : Nat) :
    Phase (run x t) ↔ ∃ n, t=2634*n+953 := by
  constructor
  · intro q
    by_cases early : t<953
    · have := apart q (h.phase 0) (by omega) (by omega)
      omega
    let n := (t-953)/2634
    by_cases close : t≤2634*n+953+1317
    · exact ⟨n,apart (h.phase n) q (by unfold n;omega) close⟩
    exact ⟨n+1,(apart q (h.phase (n+1)) (by unfold n at *;omega)
      (by unfold n at *;omega)).symm⟩
  rintro ⟨n,rfl⟩
  exact h.phase n

def detector (j : Int) (n v : Nat) : Detector :=
  ⟨j,List.ofFn (fun i : Fin (n+1) => if i.val=n then true else
    v.testBit i.val),by simp⟩

theorem detector_eq (j : Int) (n v : Nat) :
    (detector j n v).fires x ↔ Fits x j n v ∧ x (j+n)=true := by
  constructor
  · intro h
    have q := h ⟨n,by simp [detector]⟩
    simp only [detector,List.get_eq_getElem,List.getElem_ofFn,if_true] at q
    refine ⟨?_,q⟩
    intro i hi
    have e := h ⟨i,by simp [detector];omega⟩
    simp only [detector,List.get_eq_getElem,List.getElem_ofFn,if_neg (by omega : i≠n)] at e
    exact e
  rintro ⟨p,q⟩ i
  have h := i.isLt
  simp only [detector,List.length_ofFn] at h
  simp only [detector,List.get_eq_getElem,List.getElem_ofFn]
  split
  · rename_i eq
    rw [eq]
    exact q
  exact p _ (by omega)

def alarm := detector (-2352) 2648 phaseWord

theorem fires : alarm.fires x ↔ Phase x ∧ x 296=true :=
  detector_eq _ _ _

theorem Live.reports (h : Live x) (t : Nat) :
    alarm.fires (run x t) ↔ ∃ n, t=2634*n+953 ∧ output x n=true := by
  rw [fires,h.phase_iff]
  constructor
  · rintro ⟨⟨n,rfl⟩,q⟩
    exact ⟨n,rfl,(h.arrival n).2.symm.trans q⟩
  rintro ⟨n,rfl,q⟩
  exact ⟨⟨n,rfl⟩,(h.arrival n).2.trans q⟩

theorem reports (w t : Nat) :
    alarm.fires (run (input w) t) ↔ ∃ n, t=2634*n+953 ∧ bitAt (word w n)=true := by
  rw [(input_ok w).reports]
  have e (n : Nat) : output (input w) n=bitAt (word w n) :=
    ((input_ok w).arrival n).2.symm.trans (measure w n)
  simp only [e]

end Rule30.Rotor.Front.Pair.Compass.Port.Wake
