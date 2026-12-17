import Rule30.LampColumnListener
import Rule30.LampColumnProof
import Rule30.LampSpineResult

/-!
Join an unmodified run at any tick, in state zero. State 24 reports
exactly the literal hits that begin at or after joining, with delay
seventeen. Nine ticks before a report, the same site is the low
register. Its newly written value starts an infinite path of changing
data. The listener neither computes the path nor controls the run.
-/
namespace Rule30.Quick.LampColumn

open LampRelay (literal)
open LampSpine (Infinite)
open Seven.Jump (saved)

set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 11000

variable (n : Nat) (g : Fin 16) (a b : Bool) (w : List Bool)

theorem joined (r t : Nat) :
    let z := (LampRelay.code n g).row (a::b::w)
    listener (run z r) t=24 ↔
      ∃ j, r≤j ∧ r+t=j+17 ∧ literal.fires (run z j) := by
  dsimp only
  rw [delay]
  constructor
  · rintro ⟨k,rfl,e⟩
    rw [←run_add] at e
    exact ⟨r+k,by omega,by omega,(exact n g a b w _).mp e⟩
  rintro ⟨j,l,k,e⟩
  refine ⟨j-r,by omega,?_⟩
  rw [←run_add,show r+(j-r)=j by omega]
  exact (exact n g a b w _).mpr e

/-- The observer uses no clock date or input in its transition. -/
theorem reports (r t : Nat) :
    let z := (LampRelay.code n g).row (a::b::w)
    listener (run z r) t=24 ↔
      Program.value g a b=true ∧ 17≤t ∧ ∃ i, r+t=4280+70*n+8*i ∧
        LampNand.transferOf false (word (LampRelay.memory n g a b (saved w)) i)=true := by
  dsimp only
  have jn := joined n g a b w r t
  dsimp only at jn
  rw [jn]
  constructor
  · rintro ⟨j,l,y,e⟩
    obtain ⟨v,i,h,z⟩ := (LampRelay.reportsLiteral n g a b w j).mp e
    exact ⟨v,by omega,i,by omega,z⟩
  rintro ⟨v,l,i,h,z⟩
  exact ⟨r+t-17,by omega,by omega,(LampRelay.reportsLiteral n g a b w _).mpr
    ⟨v,i,by omega,z⟩⟩

/-- An earlier and a later listener give identical answers once the
later one has taken its first eighteen samples. -/
theorem synchronize (r s t : Nat) (l : r≤s) (k : 17≤t) :
    let z := (LampRelay.code n g).row (a::b::w)
    listener (run z r) (s-r+t)=24 ↔ listener (run z s) t=24 := by
  dsimp only
  have x := reports n g a b w r (s-r+t)
  have y := reports n g a b w s t
  dsimp only at x y
  rw [x,y,show r+(s-r+t)=s+t by omega,
    and_iff_right (show 17≤s-r+t by omega),and_iff_right k]

theorem provenance (r t : Nat) :
    let z := (LampRelay.code n g).row (a::b::w)
    listener (run z r) t=24 →
      4288+70*n≤r+t ∧ LampRail.Decision (run z (r+t-25)) ∧
      run z (r+t-17) 1=true ∧ run z (r+t-9) 1=false ∧
      Infinite (run z (r+t-9)) := by
  dsimp only
  intro e
  obtain ⟨j,_,y,h⟩ := (joined n g a b w r t).mp e
  obtain ⟨k,d⟩ := LampRail.provenance n g a b w h
  have p := (exact n g a b w _).mpr h
  rw [show r+t-25=j-8 by omega,show r+t-17=j by omega,show r+t-9=j+8 by omega]
  refine ⟨by omega,d,?_,?_,LampSpine.remote n g a b w h⟩
  · have f := p 0 (by decide)
    simpa [tap] using f
  rw [run_add]
  have f := p 8 (by decide)
  simpa [tap] using f

theorem listening (r : Nat) :
    let z := (LampRelay.code n g).row (a::b::w)
    Program.value g a b=true ↔
      ∃ t, 17≤t ∧ r+t<max r (4263+70*n)+1225 ∧ listener (run z r) t=24 := by
  dsimp only
  constructor
  · intro y
    obtain ⟨j,l,k,e,_⟩ := (LampSpine.listening n g a b w r).mp y
    exact ⟨j-r+17,by omega,by omega,
      (joined n g a b w r _).mpr ⟨j,l,by omega,e⟩⟩
  rintro ⟨t,_,_,e⟩
  exact ((reports n g a b w r t).mp e).1

/-- Once a listener has reported, each full pass of the path is a
continuation. It reports again exactly when the target is site one. -/
theorem returns (r t : Nat) :
    let z := (LampRelay.code n g).row (a::b::w)
    listener (run z r) t=24 → ∀ k,
      listener (run z r) (t+8+8*k)=24 ↔
        LampSpine.follow (run z (r+t-9)) (k+1)=1 := by
  dsimp only
  intro p k
  have h := (provenance n g a b w r t p).2.2.2.2
  have m := ((reports n g a b w r t).mp p).2.1
  have jn := joined n g a b w r (t+8+8*k)
  dsimp only at jn
  rw [jn,(h.path k).target,←run_add]
  constructor
  · rintro ⟨j,_,e,d⟩
    rw [show r+t-9+8*k=j by omega]
    exact d
  intro e
  exact ⟨r+t-9+8*k,by omega,by omega,e⟩

end Rule30.Quick.LampColumn
