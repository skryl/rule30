import Rule30.CouplerStripeSelectBankVoteTripleRows
import Rule30.CouplerStripeSelectBankVoteTripleTrial
import Rule30.CouplerStripeSelectBankVoteTripleReturnPath

/-! All eight physical input triples are realized on finite
patches. A fixed moving marker identifies the exact three-cell
Toffoli on every short visit. The more general target law applies
at unboundedly many deeper positions. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right Carrier.ray

theorem recurring (c a b : Bool) (n : Nat) :
    let x := seed c a b
    let u := Depth.bit a n
    let v := Depth.bit b n
    Mark (right x (date n)) ∧ Operation x (date n) c u v ∧
    Depth.Carries (post x (date n) v) 3 (4096-(7+Steps v)) (!u) ∧
    Cells (right x (date n+4096)) (target c u v ^^ !u) (u ^^ !v) v := by
  have g := initial c a b
  have e := repeatAt g n
  refine ⟨(exactMark g _).mpr ?_,operation (Flow.patchLive (by decide) (finite c a b) _) e,
    retained e,receive e⟩
  unfold date
  omega

theorem original (n : Nat) :
    Operation (Depth.base true) (date n) false (Depth.bit false n) (Depth.bit true n) := by
  have g := (recurring false false true n).2.1
  rwa [included] at g

theorem unmasked (c : Bool) (n : Nat) :
    let x := seed c true true
    let s := date (2*n)
    Operation x s c true true ∧
    Depth.Scan (right x (s+4096)) true 3 true ∧
    Depth.data (right x (s+4096)) 3=post x s true (-7) ∧
    Depth.data (Depth.done (right x (s+4096)) 3 true) 3=c := by
  have h : Depth.bit true (2*n)=true := by
    rw [Depth.bit,Depth.odd,decide_eq_false (by omega)]
    rfl
  have g := repeatAt (initial c true true) (2*n)
  rw [h] at g
  exact ⟨operation (Flow.patchLive (by decide) (finite c true true) _) g,reused g⟩

theorem deep (p : Bool) (r : Nat) :
    ∃m k a b,r<k ∧ ∀(v n : Nat) (u f g : Bool),∃y,
      Flow.Returns y p m k a b ∧
      let i := Depth.slot k
      let t := Flow.launch m k a v
      Trial (Depth.base p) y i t n u f g ∧
      Flow.output y 31 i t (n+2)=target u f g ∧
      (Flow.pause y 31 i t (n+3)=0 ↔ target u f g=Flow.phase y 31 i t (n+2)) := by
  obtain ⟨m,k,a,b,l,_,z⟩ := Flow.many p r
  refine ⟨m,k,a,b,l,?_⟩
  intro v n u f g
  obtain ⟨y,h,q⟩ := trial (Depth.base p) (Depth.slot k) (Flow.launch m k a v) n u f g
  have w := z y _ h
  exact ⟨y,w,q,raw (w.2 v).chain q⟩

end Rule30.WriteChain.Select.Bank.Vote.Triple
