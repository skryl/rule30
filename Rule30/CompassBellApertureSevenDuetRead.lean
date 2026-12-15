import Rule30.CompassBellApertureSevenDuet

namespace Rule30.Watched.Control.Seven.Edge.Duet
open PairGate (Gate eval)

def pulses (g : Gate) := (List.range 49).map (fun i => (program g).testBit i)
def reader (g : Gate) := FeedRail.rewind (pulses g) terminal

theorem routes {x : Nat} (g : Gate) (a b f e : Bool)
    (h : x%2^span a b=sample a b f e) :
    ∃ z,z.testBit 0=value g a b f e ∧ Gap (build (reader g) x) 49 (build terminal z) := by
  obtain ⟨l,v⟩ := Motion.sound (x:=x) (p:=⟨span a b,[sample a b f e]⟩)
    (List.mem_singleton.mpr h) (verified g a b f e)
  have u : (pulses g).map Motion.Op.pulse=Motion.pulses 49 (program g) := by
    simp [pulses,Motion.pulses,Function.comp_def]
  rw [←u] at l v
  have k := Match.same (n:=1) (beq_iff_eq.mp v) 0 (by decide)
  rw [show (value g a b f e).toNat.testBit 0=value g a b f e by
    cases value g a b f e <;> rfl] at k
  have z := travelBits terminal l
  rw [show (pulses g).length=49 by simp [pulses]] at z
  exact ⟨_,k,z⟩


def alter (f e : Bool) (s : Row) :=
  let y := if f then flip s 15 else s
  if e then flip y 16 else y

theorem altered {s : Row} {a b : Bool}
    (h : Prefix s (span a b) (word a b)) (f e : Bool) :
    capture (alter f e s) 64%2^span a b=sample a b f e := by
  apply Match.clip
  intro i l
  have u : span a b≤64 := by cases a <;> cases b <;> decide
  rw [captured _ _ _ (by omega)]
  cases f <;> cases e <;>
    simp only [alter,sample,if_true,if_false,Bool.false_eq_true,flip,
      Nat.testBit_xor,Nat.testBit_two_pow,h i l]
  all_goals
    by_cases p : i=14
    · subst i;simp
    by_cases q : i=15
    · subst i;simp
    simp [p,q,Ne.symm p,Ne.symm q,show (1+↑i:Int)≠15 by omega,show (1+↑i:Int)≠16 by omega]

theorem choose {s : Row} {a b : Bool}
    (h : Prefix s (span a b) (word a b)) (g : Gate) (f e : Bool) :
    Result (paste (reader g) (alter f e s)) (value g a b f e) 49 :=
  finishAt (by decide) (routes g a b f e (altered h f e))

theorem changed (s : Row) (f e : Bool) :
    alter f e s 15=(s 15 ^^ f) ∧ alter f e s 16=(s 16 ^^ e) ∧
    ∀ i : Int,i≠15 → i≠16 → alter f e s i=s i := by
  refine ⟨?_,?_,?_⟩
  · cases f <;> cases e <;> simp [alter,flip]
  · cases f <;> cases e <;> simp [alter,flip]
  intro i p q
  cases f <;> cases e <;> simp [alter,flip,p,q]

end Rule30.Watched.Control.Seven.Edge.Duet
