import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankForkTerminalTwinKeep

/-! Both control bits reach the memory on the same tick.
Immediately after the four-way update, the two nontrivial
reset dates identify exactly when different stored inputs
merge. At the final checkpoint the whole western preparation
has returned. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
open Carrier (ray Agree)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

structure Basis (x : Row) (a b : Bool) : Prop where
  left : ray x 2541 58285=b
  guard : ray x 2541 58286=a
  nextGuard : ray x 2543 58286=(a ^^ b)
  reset : ray x 2544 58287=false
  back : Agree 58287 (ray x 7056) (tape low)

theorem basis (a b : Bool) : Basis (input a b true true) a b := by
  have h := checks a b
  simp only [pulse,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨l,g⟩,n⟩,z⟩,p⟩ := h
  refine ⟨(atRay _ 2541 58285).trans l,(atRay _ 2541 58286).trans g,
    (atRay _ 2543 58286).trans n,(atRay _ 2544 58287).trans z,?_⟩
  intro j w
  have m := same p j w
  rw [physical low 0,evolve] at m
  exact m

theorem lower (a b c d : Bool) (t : Nat) (l : 3≤t) :
    Agree 58286 (ray (input a b c d) t) (ray (input a b true true) t) :=
  remain (i:=58286) (prepared a b c d).lower l

theorem arrive (a b c d : Bool) :
    let x := input a b c d
    ray x 2541 58285=b ∧ ray x 2541 58286=a ∧
    ray x 2542 58287=(b ^^ (a || ray x 3 58287)) := by
  have g := lower a b c d 2541 (by decide)
  have x := (g _ (by decide : (58285:Int)≤58286)).trans (basis a b).left
  have y := (g _ (by decide : (58286:Int)≤58286)).trans (basis a b).guard
  refine ⟨x,y,?_⟩
  change ray _ (2541+1) 58287=_
  rw [Carrier.advance,show (58287:Int)-2=58285 by decide,
    show (58287:Int)-1=58286 by decide,x,y,old,localRule]

theorem merge (a b c d : Bool) (e : a || b) (t : Nat) (l : 2544≤t) :
    Agree 58287 (ray (input a b c d) t) (ray (input a b true true) t) := by
  by_cases f : a=true
  · have z := (basis a b).guard.trans f
    exact remain (i:=58287)
      (Terminal.reset (i:=58286) (lower a b c d 2541 (by decide)) z) (by omega)
  have g := (basis a b).nextGuard.trans
    ((show ∀a b : Bool,(a || b)=true → ¬a=true → (a ^^ b)=true by decide) _ _ e f)
  exact remain (i:=58287)
    (Terminal.reset (i:=58286) (lower a b c d 2543 (by decide)) g) l

theorem restored (a b c d : Bool) :
    Agree 58286 (ray (input a b c d) 7056) (tape low) :=
  fun i h => (lower a b c d _ (by decide) _ h).trans ((basis a b).back _ (by omega))

theorem zero : tape low 58287=false := targetBit false

theorem recorded (a b c d : Bool) :
    let x := input a b c d
    let q := ray x 1 53204 && ray x 3 58287
    ray x 2544 58287=q ∧ ray x 7056 58287=q := by
  dsimp only
  rw [(prepared a b c d).west,(prepared a b c d).east]
  by_cases e : a || b
  · have p := (merge _ _ c d e 2544 (by decide) 58287 (by decide)).trans (basis a b).reset
    have v := (merge _ _ c d e 7056 (by decide) 58287 (by decide)).trans
      (((basis a b).back 58287 (by decide)).trans zero)
    rw [nor,e]
    exact ⟨p,v⟩
  have h : a=false ∧ b=false := by simpa using e
  rw [h.1,h.2]
  exact ⟨hold c d 159 (by decide),hold c d 441 (by decide)⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin
