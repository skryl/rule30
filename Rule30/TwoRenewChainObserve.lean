import Rule30.TwoRenewChainAlarm

/-!
The edit and the second arithmetic step in the original physical
frame. The raw X calculation after the edit is a new execution
starting from the single altered cell, without another installation.
-/
namespace Rule30.Two.Renewal.Sign.Chain
open Feedback.Five.OutPort (digit close)
open Routing.Op (LeftEq)

def sign (q : Query) (a : Pair) :=
  arrive (board q a) q.commandTime (-q.commandSite-origin q a)

def before (q : Query) (a : Pair) :=
  arrive (board q a) (q.elapsed a.k) (q.distance a.k-origin q a)

def after (q : Query) (a : Pair) (i : Nat) :=
  arrive (edited q a i) (q.elapsed a.k-q.writeTime i) (q.distance a.k-origin q a)

theorem first (q : Query) (a : Pair) :
    sign q a=q.pairRow a.x a.y a.k a.l (target q a) := by
  rw [sign,board,Station.translate,offset]
  funext j
  rw [arrive,Query.pairRow,Query.port_site]
  rw [show j-(Station.origin (span q a) (drift q a)+(-q.commandSite-origin q a))=
    j+2-6*q.cost by unfold origin Query.commandSite;omega]
  rfl

theorem second (q : Query) (a : Pair) : before q a=call q a (target q a) := by
  rw [before,board,Station.translate,offset,origin,
    show Station.origin (span q a) (drift q a)+(q.distance a.k-Station.origin (span q a) (drift q a))=
      q.distance a.k by omega,initial,contact]

theorem altered (q : Query) (a : Pair) {i : Nat} (l : i<a.k) :
    after q a i=reroute q a (target q a) i := by
  rw [after,edited,Station.relative,offset,origin,
    show Station.origin (span q a) (drift q a)+(q.distance a.k-Station.origin (span q a) (drift q a))=
      q.distance a.k by omega,initial,touched _ _ _ l]

theorem arithmetic (q : Query) (a : Pair) {i : Nat} (l : i<a.k) :
    let u := before q a
    let v := after q a i
    rawInput u a.l=a.x ∧ rawInput v a.l=a.x ∧
    value u a.l=result a.x (firstZero q a) ∧
    value v a.l=result a.x (firstZero q a ^^ exposed a i) ∧
    (value v a.l≠value u a.l ↔ a.y/2/4^i<2) ∧
    (final a v 0≠final a u 0 ↔ a.y/2/4^i<2 ∧ a.x≤1) := by
  dsimp only
  rw [second,altered _ _ l]
  obtain ⟨r,e⟩ := issued q a (target q a)
  obtain ⟨s,f⟩ := revised q a (target q a) l
  obtain ⟨p,t,_⟩ := output _ _ _ r
  obtain ⟨z,m,_⟩ := output _ _ _ s
  obtain ⟨_,_,g,h,_⟩ := changes q a (target q a) l
  rw [e] at t
  rw [f] at m
  exact ⟨p,z,t,m,g,h⟩

theorem high_site (q : Query) (a : Pair) (u : Nat) (j : Int) :
    run (high q a (target q a)) u j=
      run (board q a) (13*q.cost+10+u) (origin q a+(j-(6*q.cost+6))) := by
  have e : high q a (target q a)=arrive (initial q a) (13*q.cost+10) (6*q.cost+6) :=
    funext (q.bank_site _)
  rw [e,board,Station.translate]
  unfold arrive shift origin
  rw [Recurrent.translate,Recurrent.translate,←run_add]
  rw [show Station.origin (span q a) (drift q a)+(j-(6*q.cost+6))-
    Station.origin (span q a) (drift q a)=j-(6*q.cost+6) by omega]

def newDigit (q : Query) (a : Pair) (i : Nat) :=
  let r := run (board q a) (q.writeTime i)
  let j := origin q a+q.writeSite i
  2*(r j).toNat+(r (j+5)).toNat

theorem measured (q : Query) (a : Pair) (i : Nat) :
    newDigit q a i=digit (close (start (high q a (target q a)) i)) := by
  rw [newDigit,digit,written,written,high_site,high_site,Query.writeTime,Query.writeSite]
  rw [show (4:Int)-18*i-11= -18*i-7 by omega,
    show origin q a+(9-18*i-11-(6*q.cost+6))=origin q a+(-18*i-7-(6*q.cost+6))+5 by omega]

theorem recaptured (q : Query) (a : Pair) {i : Nat} (l : i<a.k) :
    let x := board q a
    let t := q.writeTime i
    let j := origin q a+q.writeSite i
    run x t j=decide (2≤newDigit q a i) ∧ run x (t+2) (j-2)=run x t j := by
  let k := a.k-i-1
  have v : i+(k+1)=a.k := by unfold k;omega
  have r : Feedback.Five.OutPort.Armed (high q a (target q a))
      (bank (a.y/2) (i+(k+1))) (tape a.x a.l (target q a)) := by
    rw [v]
    exact (q.issued a.y a.k (tape a.x a.l (target q a))).1.head.2.2.2
  obtain ⟨_,_,p,c,_⟩ := reread r
  rw [high_site,high_site] at c
  dsimp only
  constructor
  · rw [measured]
    rw [high_site] at p
    exact p
  rw [Query.writeTime,Query.writeSite,
    show 13*q.cost+10+(26*i+11)+2=13*q.cost+10+(26*i+13) by omega,
    show origin q a+(-18*i-7-(6*q.cost+6))-2=
      origin q a+(-18*i-9-(6*q.cost+6)) by omega]
  exact c

theorem program {Q : Type} (q : Query) (a : Pair) (p : Q → Instr Q)
    (entry nextLabel dest : Bool → Q) (r t : Q) (h : addresses p entry nextLabel dest r t) :
    decode (sign q a) a.k a.l dest=
      iterateSource (Two.step p) (⟨entry (!q.accept),a.x,a.y⟩ : Config Q) 4 := by
  rw [first]
  exact (q.four a.x a.y a.k a.l _ a.first a.second p _ _ _ _ _ h).2.2

end Rule30.Two.Renewal.Sign.Chain
