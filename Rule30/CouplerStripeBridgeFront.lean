import Rule30.CouplerStripeBridgeDepend

/-! Change the corresponding binary digit of the register by
adding its place value. The first difference travels west at full
speed across the incoming pin, the write and its immediate echo.
Earlier results, old target and second target all agree. -/
namespace Rule30.WriteChain.Bridge
open Strip (stripe high low alternating)
open Halo (Start Rim Near Mark Span)
open Abacus
open Forge (focus)
open Rule30.Coupler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Different (y z : Row) (j : Int) :=
  (∀p<j,y p=z p) ∧ y j≠z j

def Response (y z : Row) (k : Nat) :=
  record y k=record z k ∧ before y k=before z k ∧ next y k=next z k ∧
  Different (run y (tick k)) (run z (tick k)) (atSite k+2) ∧
  Different (run y (tick k+1)) (run z (tick k+1)) (atSite k+1) ∧
  Different (run y (tick k+2)) (run z (tick k+2)) (atSite k)

theorem respond {k n : Nat} (a b : Nat) (l : k<width n) :
    Response (field n (a+2^k) b) (field n a b) k := by
  have p := active n a b
  have q := active n (a+2^k) b
  have u := p.write l
  have v := q.write l
  have h := same a b l
  have g := geometry k
  have r := warm b l
  have s : Counter.ready k≤base n b+a := Nat.le_trans r (Nat.le_add_right _ _)
  have e : before (field n (a+2^k) b) k=before (field n a b) k :=
    h.after _ _ (by omega)
  have f : next (field n (a+2^k) b) k=next (field n a b) k :=
    h.after _ _ (by omega)
  have z : pin (field n (a+2^k) b) k≠pin (field n a b) k := by
    rw [v.incoming,u.incoming,RawCounter.target,RawCounter.target,
      show stamp (base n b+(a+2^k)) k=stamp (base n b+a) k+2^k by unfold stamp;omega,
      (Counter.clock k).flip _ (show Counter.ready k≤stamp (base n b+a) k by
        unfold stamp;omega)]
    simp
  have c : result (field n (a+2^k) b) k≠result (field n a b) k := by
    rw [u.pass.2.1,v.pass.2.1,e]
    simpa using z
  have d : echo (field n (a+2^k) b) k≠echo (field n a b) k := by
    rw [u.pass.2.2.2,v.pass.2.2.2,f]
    simpa using c
  refine ⟨?_,e,f,⟨fun j x => h.after _ _ (by omega),z⟩,
    ⟨fun j x => h.after _ _ (by omega),c⟩,⟨fun j x => h.after _ _ (by omega),d⟩⟩
  rw [p.record (Nat.le_of_lt l),q.record (Nat.le_of_lt l),
    ←Nat.add_assoc,lowFixed s]

end Rule30.WriteChain.Bridge
