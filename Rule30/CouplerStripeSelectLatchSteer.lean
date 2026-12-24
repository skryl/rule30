import Rule30.CouplerStripeSelectLatchDelay

/-! A stored choice changes a later physical addressed write after an arbitrary finite number of independent address updates. -/
namespace Rule30.WriteChain.Select.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

open Switch.Register (right advance Shared)
open Return (Lower Dock)

def source (rs : List Gate.Op) (bs : List Bool) (b p : Bool) :=
  seed (Gate.tape rs) (Gate.size rs) (relay bs) (b,p)

theorem handed (rs : List Gate.Op) (bs : List Bool) (b p : Bool) :
    Gate.Has (right (source rs bs b p) (date bs)) rs b := by
  have u := Gate.positive rs
  exact recall _ _ (by omega) bs b p

theorem next (rs : List Gate.Op) (bs : List Bool) (n : Nat) (r : Record) (b p : Bool) :
    let x := source (.put n r::rs) bs b p
    Action x (date bs) (Gate.size rs) n r b ∧
    Gate.Has (right x (date bs+delay n)) rs (emit r b) := by
  have h := handed (.put n r::rs) bs b p
  have v := Gate.step h
  rw [←Switch.Register.add] at v
  rw [Gate.Has,Gate.tape,Gate.size] at h
  have u := Gate.positive rs
  exact ⟨(h.ready (by omega)).act,v⟩

theorem distinguish (rs : List Gate.Op) (bs : List Bool) (n : Nat) (r : Record) (p : Bool) :
    let qs := Gate.Op.put n r::rs
    let x := source qs bs false p
    let y := source qs bs true p
    let t := date bs+delay n
    let j := Gate.size rs
    (∀k,(x k ^^ y k)=decide (k=pos (Gate.size qs) (relay bs))) ∧
    (right x t (j+2) ^^ right y t (j+2))=true ∧
    (right x t (j+5) ^^ right y t (j+5))=true := by
  dsimp only
  have a := (next rs bs n r false p).1.memory
  have c := (next rs bs n r true p).1.memory
  have v := Gate.positive (.put n r::rs)
  rw [a.1,c.1,a.2.2.2.1,c.2.2.2.1]
  refine ⟨fun k => only _ _ _ _ _ (by omega),?_⟩
  simp [left,other]

theorem onward (rs qs : List Gate.Op) (bs : List Bool) (b p : Bool) :
    Gate.Has (right (source (rs++qs) bs b p) (date bs+Gate.elapsed rs)) qs (Gate.follow rs b) := by
  rw [Switch.Register.add]
  exact Gate.route _ _ _ (handed _ _ _ _)

end Rule30.WriteChain.Select.Latch
