import Rule30.CouplerStripeSelectRearmSeed

/-! The first occurrence at the west-moving station is exactly
the terminal handoff. Every sixth tick afterward repeats there. -/
namespace Rule30.WriteChain.Select.Rearm
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Switch.Register (right)

theorem stage (f : Bool) (rs : List Record) (b : Bool)
    (xs : List Code.Entry) (a : Code.Entry) (ys : List Code.Entry)
    (p : program rs=xs++a::ys) :
    Action (fun j => seed f rs b (j-origin rs)) (Code.elapsed xs)
      (Code.size ys) a.1 a.2 (Code.value xs b) := by
  have r : (fun j => seed f rs b (j-origin rs))=field f (program rs) b := by
    funext j
    rw [seed,show origin rs+(j-origin rs)=j by omega]
  rw [r,p]
  exact (Code.run xs (a::ys) b (ready f _ _)).ready.act

theorem launched (f : Bool) (rs : List Record) (b : Bool) :
    Armed (ray (seed f rs b) (time rs)) f (follow rs b) := by
  have h : ray (seed f rs b) (time rs)=right (field f (program rs) b) (time rs) := by
    funext j
    rw [aim,twice,Int.sub_self,Int.zero_add]
  rw [h,←passed]
  exact armed f _ _

theorem early (f : Bool) (rs : List Record) (b : Bool) (t : Nat) (l : t<time rs) :
    ¬mark (ray (seed f rs b) t) 0 f := by
  intro h
  apply silent f (Code.short rs) (footer rs) b t l
  intro k u
  change right (field f (program rs) b) t (origin rs-2*↑t-20+↑k)=_
  rw [show origin rs-2*↑t-20+↑k=origin rs-2*↑t+(0-20+↑k) by omega,←aim,h k u]

theorem schedule (f : Bool) (rs : List Record) (b : Bool) (t : Nat) :
    mark (ray (seed f rs b) t) 0 f ↔ time rs≤t ∧ (t-time rs)%6=0 := by
  by_cases l : t<time rs
  · exact iff_of_false (early f rs b t l) (by omega)
  have e := (launched f rs b).exact (t-time rs)
  rw [←Carrier.add,show time rs+(t-time rs)=t by omega] at e
  exact ⟨fun v => ⟨by omega,e.mp v⟩, fun v => e.mpr v.2⟩

theorem repeatAt (f : Bool) (rs : List Record) (b : Bool) (k : Nat) :
    Armed (ray (seed f rs b) (time rs+6*k)) f (address f (follow rs b) k) := by
  rw [Carrier.add]
  exact (launched f rs b).every _

theorem answers (f : Bool) (rs : List Record) (b : Bool) (k : Nat) :
    let y := ray (seed f rs b) (time rs+6*k)
    let c := address f (follow rs b) k
    Command y 0 c ∧ y (-10)=true ∧ y (-6)=false ∧
    Window (ray y 6) 0 (!c) (!c) ∧ Command (ray y 6) 0 (c ^^ f) := by
  have h := repeatAt f rs b k
  exact ⟨h.control,h.memory.1,h.memory.2,h.answers,h.again.control⟩

end Rule30.WriteChain.Select.Rearm
