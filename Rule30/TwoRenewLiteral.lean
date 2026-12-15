import Rule30.TwoFiveDevice

/-!
A general literal operation for dense 19-bit commands. The first
18 bits alone protect the unread tape. The remaining bit can be
changed at execution time, independently of all subsequent commands.
-/
namespace Rule30.Two.Renewal
open Feedback.Five Feedback Recurrent Control Packet Routing Routing.Op

def short (q : Nat) : Op := ⟨13,18,q,10⟩

structure Literal (q : Bool → Nat) : Prop where
  protected18 : (short (q false)).Safe
  valid : ∀ d, (Dense.cmd (q d)).Safe
  common : ∀ d, agree 18 (q d) (q false)=true
  digit : ∀ d, (q d).testBit 18=d
  opposite : ∀ d, q d ^^^ (1 <<< 18)=q (!d)

namespace Literal

private def front (r : Row) : Row := fun i => r (i-1)

private theorem shifted (r : Row) (q u : Nat) (j : Int) :
    (short q).turn (front r) j=(Dense.cmd u).turn r j := by
  change run (fun i => r (i-1)) 13 (j+13-18)=run r 13 (j+13-19)
  rw [translate,show j+13-18-1=j+13-19 by omega]

theorem edit {q : Bool → Nat} (l : Literal q) {x y : Row} {d : Bool} {s : State}
    (a : Held x ((Dense.cmd (q d)).load y) s) :
    x (-1)=d ∧ Held (toggle x (-1)) ((Dense.cmd (q (!d))).load y) s := by
  obtain ⟨p,k⟩ := readied (l.valid d) a.base
  have h : Has x (-19) 19 (q d) := p
  refine ⟨(h 18 (by decide)).symm.trans (l.digit d),?_,?_⟩
  · have f : (short (q false)).Present (front x) := by
      intro i hi
      change i<18 at hi
      change (q false).testBit i=x (-18+i-1)
      rw [show (-18:Int)+i-1= -19+i by omega]
      exact (Has.replace h (m:=18) (by decide) (l.common d) i hi)
    have e : LeftEq (front x) (front (toggle x (-1))) := by
      intro i hi
      rw [front,front,toggle,if_neg (by omega)]
    have z : (Dense.cmd (q (!d))).Present (toggle x (-1)) := by
      have u := changed h 18
      rw [show (-19 : Int)+↑(18:Nat)= -1 by decide,l.opposite] at u
      exact u
    have r := ready (l.valid (!d)) y
    intro i hi
    apply recover (l.valid (!d)) (n:=(-i).toNat) z r.1 _ i (by omega) hi
    intro j _ hj
    have v := shield l.protected18 f e j hj
    rw [shifted x _ (q d),shifted _ _ (q (!d)),k j hj] at v
    exact v.symm.trans (r.2 j hj).symm
  intro i hi
  rw [toggle,if_neg (by omega)]
  exact a.data i hi

end Literal
end Rule30.Two.Renewal
