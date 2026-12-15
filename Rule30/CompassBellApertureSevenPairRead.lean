import Rule30.CompassBellApertureSevenPairTable

namespace Rule30.Watched.Control.Seven.Edge.PairGate

def pulses (g : Gate) := (List.range 55).map (fun i => (program g).testBit i)
def reader (g : Gate) := FeedRail.rewind (pulses g) terminal

theorem routes {x : Nat} (g : Gate) (a b f e : Bool)
    (h : x%2^widthAt a b=sample a b f e) :
    ∃ z,z.testBit 0=value g a b f e ∧ Gap (build (reader g) x) 55 (build terminal z) := by
  obtain ⟨l,v⟩ := Motion.sound (x:=x) (p:=⟨widthAt a b,[sample a b f e]⟩)
    (List.mem_singleton.mpr h) (verified g a b f e)
  have u : (pulses g).map Motion.Op.pulse=Motion.pulses 55 (program g) := by
    simp [pulses,Motion.pulses,Function.comp_def]
  rw [←u] at l v
  have k := Match.same (n:=1) (beq_iff_eq.mp v) 0 (by decide)
  rw [show (value g a b f e).toNat.testBit 0=value g a b f e by
    cases value g a b f e <;> rfl] at k
  have z := travelBits terminal l
  rw [show (pulses g).length=55 by simp [pulses]] at z
  exact ⟨_,k,z⟩

def alter (f e : Bool) (s : Row) := if f then flip (copy e s) 2 else copy e s

theorem altered {s : Row} {a b : Bool}
    (h : Prefix s (widthAt a b) (wordAt a b)) (f e : Bool) :
    capture (alter f e s) 64%2^widthAt a b=sample a b f e := by
  apply Match.clip
  intro i l
  have u : widthAt a b≤64 := by cases a <;> cases b <;> decide
  rw [captured _ _ _ (by omega),alter,tweak]
  have t : copy e s (1+↑i)=(toggled e (wordAt a b)).testBit i := by
    have v := Match.same (capturedInput h e) i l
    rw [captured _ _ _ (by omega),sampleWord,←initial _ _ _ l] at v
    exact v
  cases f
  · exact t
  simp only [if_true,flip,Nat.testBit_xor,Nat.testBit_two_pow,t]
  by_cases q : i=1
  · subst i;simp
  simp [q,Ne.symm q,show ¬(1+↑i:Int)=2 by omega]

theorem choose {s : Row} {a b : Bool}
    (h : Prefix s (widthAt a b) (wordAt a b)) (g : Gate) (f e : Bool) :
    Result (paste (reader g) (alter f e s)) (value g a b f e) 55 :=
  finishAt (by decide) (routes g a b f e (altered h f e))

theorem computed (n : Nat) (a b : Bool) :
    run (launched n a b) (readTime n) 2=first a b ∧
    run (launched n a b) (readTime n) 17=second a b := by
  have h := (assembled n a b).2 1 (by cases a <;> cases b <;> decide)
  exact ⟨h.trans (by cases a <;> cases b <;> decide +kernel),generated n a b⟩

end Rule30.Watched.Control.Seven.Edge.PairGate
