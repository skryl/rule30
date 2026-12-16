import Rule30.PentaTollSwiftBootSignal
import Rule30.PentaTollSwiftStorage

/-! The initial Triad pass writes the entire next generation on
raw lamps with no hypothesis on the eastern evolution, no edits,
and no computation of that output during installation. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot
open Literal (Token)
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem wordIn (w : List Token) (x : Row) :
    Eye.record Nine.fixed.address (receive cards (menu w) x) 0 (width w)=w := by
  let v : Nat → Bool := fun _ => false
  have h : Nine.fixed.Line w (Nine.fixed.seedBit w) v := by
    constructor
    intro j
    simp only [Nine.fixed.seedBit_iff,v,Bool.false_eq_true,false_and,exists_false,or_false]
  have z := h.head (by intro k b;contradiction)
  rw [Nine.Code.record_eq _ (fun i l => loadedBit w x l)]
  exact z

variable {w : List Token} {x : Row}

theorem sweep (e : Fits x cards (menu w)) :
    let r := Triad.read Universal.program false w
    r.last=carry (control cards) (receive cards (menu w) x) (width w) ∧
    r.out=Eye.record Nine.fixed.target (voice x) 0 (3*width w) ∧
    (r.high=true ↔ ∃t,t<length*width w ∧ plate.fires (run x t)) := by
  let u := Nine.Repeat.unit Station.template.s
  let f := flow u (menu w) x
  have a := (consistent u (menu w) e).sweep 0 (width w)
  have b : f.got 0 (width w)=w := wordIn w x
  have c : f.phase 0=false := rfl
  dsimp only at a
  unfold f at b c
  rw [b,c,Nat.zero_add,Nat.mul_zero] at a
  refine ⟨a.1,a.2.1,a.2.2.trans ?_⟩
  constructor
  · rintro ⟨i,_,l,t⟩
    exact ⟨length*i+11235,by unfold length;omega,(e.fires _).mpr ⟨i,rfl,t⟩⟩
  rintro ⟨t,l,h⟩
  obtain ⟨i,rfl,z⟩ := (e.fires t).mp h
  exact ⟨i,by omega,by unfold length at l;omega,z⟩

theorem autonomous (w : List Token) :
    let x := board w
    let r := Triad.read Universal.program false w
    (∀i : Int,8≤i → x i=false) ∧
    (∀t,sparse (run x) t ↔ plate.fires (run x t)) ∧
    r.out=Eye.record Nine.fixed.target (voice x) 0 (3*width w) ∧
    (r.high=true ↔ ∃t,t<length*width w ∧ plate.fires (run x t)) :=
  ⟨east w,fun t => ((loaded w).every t).1,(sweep (loaded w)).2⟩

end Rule30.Penta.Toll.Swift.Hold.Boot
