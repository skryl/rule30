import Rule30.QuickLibraryChainTable

/-!
The literal output of any of the sixteen tables can be the input
of the remaining scan. The requested inputs and future data can
be realized simultaneously, arbitrarily late on the same orbit.
The truth-table number selects an observation time.
-/
namespace Rule30.Quick.Seven.Library.Chain.Switch
open Braid

def chosen (m : Nat) : Visit := ⟨choose (q m),m/2⟩

theorem forward (m : Nat) :
    ((chosen m).advance base).launch=tick m+2+(wait (q m)+1) ∧
      ((chosen m).advance base).address base=(cell m 0 ^^ (!prior m)) := by
  have time : ((chosen m).advance base).launch=tick m+2+(wait (q m)+1) := by
    rw [((chosen m).progression available).1]
    change (choose (q m)).fire base (m/2)+1=_
    rw [when,Nat.add_assoc]
  have e : ((chosen m).advance base).stage.input base=10 := r3
  refine ⟨time,?_⟩
  change moving base ((chosen m).advance base).launch
    (((chosen m).advance base).stage.input base)=_
  rw [time,e]
  exact selected_time m

def after (f : Fin 16) (i : Nat) : Stage := ⟨3,194+384*i+delay f⟩

def carry (f : Fin 16) (m : Nat) : Visit := ⟨after f (index m),m/4⟩

theorem starts (f : Fin 16) (m : Nat) :
    (carry f m).launch=tick m+2+delay f := by
  change m/4*1536+(194+384*index m+delay f)=tick m+2+delay f
  rw [phase,tick]
  omega

theorem transfer (f : Fin 16) (m : Nat) :
    (carry f m).address base=(cell m 0 ^^ f.val.testBit (index m)) := by
  have e : (carry f m).stage.input base=10 := r3
  change moving base (carry f m).launch ((carry f m).stage.input base)=_
  rw [starts,e]
  exact function f m

private theorem signs (a b : Bool) (n : Nat) :
    let i := a.toNat+2*b.toNat
    q (4*n+i)=a ∧ r (4*n+i)=b ∧ index (4*n+i)=i ∧ (4*n+i)/4=n := by
  let i := a.toNat+2*b.toNat
  have lo : i<4 := by unfold i;cases a <;> cases b <;> decide
  have e : index (4*n+i)=i := by rw [phase];omega
  have inj : ∀ u v x y : Bool,
      u.toNat+2*v.toNat=x.toNat+2*y.toNat → u=x ∧ v=y := by decide +kernel
  have g := inj (q (4*n+i)) (r (4*n+i)) a b e
  exact ⟨g.1,g.2,e,by omega⟩

theorem program (f : Fin 16) (a b z : Bool) (ops tail : List Bool) (k : Nat) :
    ∃ m≥k, q m=a ∧ r m=b ∧ cell m 0=z ∧
      (carry f m).operands base ops.length=ops ∧
      ∀ i<tail.length, ((carry f m).path base ops.length).word base (i+1)=tail[i]?.getD false := by
  let i := a.toNat+2*b.toNat
  let value := z ^^ f.val.testBit i
  let c := after f i
  let n := c.request base value tail k ops
  obtain ⟨x,y,g,l⟩ := signs a b n
  have hi : k≤n := c.bound base value tail k ops
  let m := 4*n+i
  have h : carry f m=⟨c,n⟩ := by
    change (⟨after f (index (4*n+i)),(4*n+i)/4⟩ : Visit)=_
    rw [g,l]
  have u := c.program available value tail k ops
  refine ⟨m,by unfold m;omega,x,y,?_,by rw [h];exact u.2.1,by rw [h];exact u.2.2⟩
  have e : (carry f m).address base=value := by rw [h];exact u.1
  rw [transfer,show index m=i from g] at e
  change (cell m 0 ^^ f.val.testBit i)=(z ^^ f.val.testBit i) at e
  cases c : cell m 0 <;> cases z <;> cases d : f.val.testBit i <;> simp [c,d] at e ⊢

end Rule30.Quick.Seven.Library.Chain.Switch
