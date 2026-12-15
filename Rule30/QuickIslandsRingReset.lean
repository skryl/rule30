import Rule30.QuickIslandsRingCode

/-! A silent 240-tick operation can also replace the stored bit.
With a fixed-length list of these operations the register computes
whether any input one was present. -/
namespace Rule30.Quick.Islands.Ring
open Decade (Rail packed)
open Seven.Mixer (Good)

def flush : Pulse := ⟨54,Seven.Mixer.Op.clear.schedule⟩

def save : Option Bool → Pulse
  | none => phase false false
  | some b => chain flush (chain trim (chain (Islands.start b) idle))

def select (o : Option Bool) (r : Rail) := before (save o) r

theorem span_save (o : Option Bool) : (save o).length=240 := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

variable {r : Rail} {v : Bool} {x : Row} {a : Nat} {o : Option Bool}

theorem Aligned.select (h : Aligned r a) (o : Option Bool) :
    Aligned (Ring.select o r) (a+34560) := by
  rw [Ring.select,before,span_save]
  exact h.extend _ _ _

theorem reset_quiet {y : Nat} (h : Good v y) :
    Quiet Seven.Mixer.Op.clear.schedule 54 v false y := by
  have q := Seven.Mixer.contract .clear h
  refine ⟨q.legal,q.next,?_⟩
  intro t l m
  have a := ((q.alarm false t l).mp m).1
  contradiction

theorem setting (h : State (select o r) v x) :
    Silent x 240 ∧ State r (o.getD v) (run x 240) ∧ x 0=o.isNone := by
  cases o with
  | none =>
    have g := Islands.step false false (r:=r) h
    refine ⟨fun t l b => by have := ((g.1 _ l).mp b).1;contradiction,(by simpa using g.2.1),?_⟩
    obtain ⟨z,p,rfl⟩ := h
    rw [select,save,phase,together,Islands.start,if_neg (by decide),idle,together,
      pair,together]
    exact (rest_quiet p).legal.pin _ 0 (by decide)
  | some b =>
    rw [select,save,together,together,together] at h
    obtain ⟨a,w⟩ := travel (n:=54) (f:=Seven.Mixer.Op.clear.schedule)
      (v:=v) (w:=false) reset_quiet h
    obtain ⟨c,y⟩ := travel (n:=66) (f:=bridge) (v:=false) (w:=false) bridge_quiet w
    obtain ⟨d,z⟩ := Islands.write b y
    obtain ⟨e,t⟩ := still z
    rw [←run_add,←run_add,←run_add,Bool.false_xor] at t
    refine ⟨?_,?_,?_⟩
    · exact a.add (c.add (d.add e))
    · exact t
    obtain ⟨k,p,rfl⟩ := h
    exact (reset_quiet p).legal.pin _ 0 (by decide)

end Rule30.Quick.Islands.Ring
