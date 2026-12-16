import Rule30.CopperPath
import Rule30.MovingLinkLock

/-! The quiet sender remains incompatible with a complete extension
through the next station, even during the transient before lock.
Nor can the preamble recur at the same station. -/
namespace Rule30.Copper
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

variable {x : Row} {d : Int} {T : Nat}

private def shield (t : Nat) := stage Coupler.upperBit Coupler.upperBitPath t

set_option maxRecDepth 6000
set_option maxHeartbeats 4500000 in
private theorem quietTransient : ∀ t : Fin 42, let s := shield t.val
    s.bits<2^s.fixed ∧
    (¬∀ i : Fin 16, i.val<s.fixed → s.bits.testBit i.val=ground (3+t.val) (40-i.val)) ∧
    (0<t.val → ¬∀ i : Fin 6, i.val<s.fixed → s.bits.testBit i.val=Coupler.stock.testBit i.val) :=
  by decide +kernel

theorem quietBarrier (h : Coupler.Panel x d) (a : x (d+31)=true) (T : Nat) :
    ¬Lower (run x T) (d+41) (3+T) ∧
    (0<T → ¬Coupler.Panel (run x T) d) := by
  by_cases v : T<42
  · have u : (shield T).holds (run x T) d :=
      atStage h.1 (show Coupler.upperBit.holds x d from ⟨44,by decide,h.input a⟩)
        (Or.inl Coupler.lockPath) (Nat.le_of_lt v)
    obtain ⟨l,r,f⟩ := quietTransient ⟨T,v⟩
    constructor
    · intro g
      apply r
      intro i z
      rw [forcedBit u l z,show d+1+↑i.val=d+41-↑(40-i.val:Nat) by omega,g]
    intro t g
    apply f t
    intro j o
    exact (forcedBit u l o).trans (g.2 _ (by omega)).symm
  have k := MovingLink.preserved (y:=run (run x 42)) (h.block a).2
    (MovingLink.driven _ d) (T-42)
  rw [←run_add,show 42+(T-42)=T by omega,show 46+(T-42)=4+T by omega] at k
  constructor
  · intro g
    apply MovingLink.eight k
    intro i
    rw [show d+1+↑i.val=d+41-↑(40-i.val:Nat) by omega,g]
    simp only [ground,field,show (3+T)%13=(4+T+12)%13 by omega]
  intro _ g
  have a' := (lined h.1 g.1)
  obtain ⟨r,y,z⟩ := a'
  obtain ⟨_,u,m,b⟩ := k
  rw [show (4+T)%13=4 by omega] at m
  have e : ∀ v∈safe 4, ¬∀ i : Fin 11, v.testBit i.val=Coupler.stock.testBit i.val :=
    by decide +kernel
  exact e u m (fun i => (b i.val i.isLt).trans (g.2 _ (by omega)).symm)

end Rule30.Copper
