import Rule30.CyclicScanHornEncoreTrace

/-! At every surviving 0100 visit the second pop generates a literal 1000. Changing only the occupied output bit can remove it. Two residual source zeros drain, then the next raw four-bit head and its separate presence signal agree with the edited appendant. -/
namespace Rule30.CyclicScan.Horn.Encore
open HiddenTile.Holly
open HiddenTile.Holly.Home.Nine
open Refeed
open Symbol
set_option Elab.async false

def output (x : Row) := if x 7 then [] else cells (run x 1)
def continued (a : Bool) := if a then bits left else []
def resume (a : Bool) : CTS.Config program := ⟨⟨2,by decide⟩,false::false::continued a⟩

theorem draining (p q r : Nat) :
    source (input p q true true) (4*turnAt p q r+2)=resume true := by
  rw [later,later,groups,←line,turnAt,show late p q=boundary p q true from rfl,
    after,spin,if_pos (by omega)]
  rfl

theorem consumed (p q r : Nat) (w : Bool) :
    iterateSource CTS.next (resume w) 2=source (input p q w true) (4*(turnAt p q r+1)) := by
  rw [groups,←line,turnAt,show late p q=boundary p q true from rfl,
    Nat.add_assoc,after]
  cases w
  · rfl
  rw [spin,if_neg (by omega)]
  rfl

variable {x : Row} {p q r : Nat} {a : Bool}

theorem Pin.output (g : Pin x p q r a) :
    Encore.output x=continued a := by
  rw [Encore.output,g.read,g.written]
  cases a <;> rfl

theorem writeAt (g : Ready x p q a true) (r : Nat) (u v w : Bool) :
    let t := time p q r
    let z := experiment x p q r u v w
    let old := witness x p q r u v
    old 7=(!v) ∧ output old=continued v ∧
    z t 7=(!w) ∧ (∀i,i≠7 → z t i=old i) ∧
    cells (z (t+1))=bits (H w) ∧ output (z t)=continued w := by
  have b := armed g r u v
  have d := replaced g r u v w
  have f (m : Nat) : experiment x p q r u v w (time p q r+m)=
      run (rewriteBit x p q r u v w) m := by
    rw [experiment,if_neg (by omega),Nat.add_sub_cancel_left]
  have l := f 0
  rw [Nat.add_zero] at l
  dsimp only
  rw [l,f]
  exact ⟨b.read,b.output,d.read,(untouched _ _).2,d.written,d.output⟩

theorem retried (g : Ready x p q a true) (r : Nat) (u w : Bool) :
    let x' := experiment x p q r u true w
    let k := turnAt p q r
    let old := witness x p q r u true
    let t := time p q r
    (source (input p q true true) (4*k+2)).tape=false::false::output old ∧
    (resume w).tape=false::false::output (x' t) ∧
    iterateSource CTS.next (resume w) 2=source (input p q w true) (4*(k+1)) ∧
    rawHead (x' (tick (k+1))) p q (k+1)=cells (x' (t+1)) ∧
    (if x' (tick (k+1)+1438) sensor then rawHead (x' (tick (k+1))) p q (k+1)
      else [])=output (x' t) := by
  have d := writeAt g r u true w
  have h := reach p q r
  have e := (replaced g r u true w).display (j:=turnAt p q r+1) (by omega)
  have t : line p q w true (turnAt p q r+1)=spin w (2*r+1) := by
    rw [turnAt,show late p q=boundary p q true from rfl,Nat.add_assoc,after]
  have m : bits (head (spin w (2*r+1)))=bits (H w) := by
    cases w
    · rfl
    rw [spin,if_neg (by omega)]
    rfl
  rw [t,m] at e
  have f : rawHead (experiment x p q r u true w (tick (turnAt p q r+1))) p q
      (turnAt p q r+1)=bits (H w) := by
    rw [experiment,if_neg (by omega)]
    exact e
  have z := (sensors g r u true w (tick (turnAt p q r+1)+1438)).1
  rw [branchAt,if_neg (by omega)] at z
  have b := (ready p q w true).high (turnAt p q r+1)
  rw [←z,ended,show boundary p q true=late p q from rfl,and_iff_left
    (show late p q≤turnAt p q r+1 by unfold turnAt;omega)] at b
  dsimp only
  rw [d.2.1,d.2.2.2.2.2,d.2.2.2.2.1,f,draining]
  refine ⟨rfl,rfl,consumed _ _ _ _,rfl,?_⟩
  cases w
  · rw [if_neg (by rw [b.mpr rfl];decide)]
    rfl
  rw [if_pos (by rw [←Bool.not_eq_false,b];decide)]
  rfl

end Rule30.CyclicScan.Horn.Encore
