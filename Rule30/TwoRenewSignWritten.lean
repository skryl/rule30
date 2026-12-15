import Rule30.TwoRenewSignMode

/-!
The actual high data bit, its reread two ticks later, and the
effect of changing that bit on the stationary zero receiver.
-/
namespace Rule30.Two.Renewal.Sign.Query
open Feedback.Five (detector)
open Feedback.Five.OutPort (Armed digit close)
open Recurrent (translate toggle)

def writeTime (q : Query) (i : Nat) := 13*q.cost+10+(26*i+11)
def writeSite (q : Query) (i : Nat) : Int := -18*i-7-(6*q.cost+6)
def register (q : Query) (n k : Nat) := q.bankRow (q.initial n k (q.target k))

theorem opened (q : Query) (n k : Nat) :
    Armed (q.register n k) (bank (n/2) k) (q.target k) :=
  (q.issued n k (q.target k)).1.head.2.2.2

theorem register_site (q : Query) (n k t : Nat) (j : Int) :
    run (q.register n k) t j=
      run (q.board n k) (13*q.cost+10+t) (q.place k+(j-(6*q.cost+6))) := by
  have e : q.register n k=fun z =>
      run (q.initial n k (q.target k)) (13*q.cost+10) (z-(6*q.cost+6)) :=
    funext (q.bank_site _)
  rw [at_site,e,translate,←run_add,show q.place k+(j-(6*q.cost+6))-q.place k=
    j-(6*q.cost+6) by omega]

def writtenDigit (q : Query) (n k i : Nat) :=
  let r := run (q.board n k) (q.writeTime i)
  let j := q.place k+q.writeSite i
  2*(r j).toNat+(r (j+5)).toNat

theorem measured (q : Query) (n k i : Nat) :
    q.writtenDigit n k i=digit (close (start (q.register n k) i)) := by
  rw [writtenDigit,digit,written,written,register_site,register_site,writeTime,writeSite]
  rw [show (4:Int)-18*i-11= -18*i-7 by omega,
    show q.place k+(9-18*i-11-(6*q.cost+6))=q.place k+(-18*i-7-(6*q.cost+6))+5 by omega]

theorem recaptured (q : Query) (n k i : Nat) (l : i<k) :
    let x := q.board n k
    let t := q.writeTime i
    let j := q.place k+q.writeSite i
    run x t j=decide (2≤q.writtenDigit n k i) ∧ run x (t+2) (j-2)=run x t j := by
  obtain ⟨m,rfl⟩ : ∃ m, k=i+(m+1) := ⟨k-i-1,by omega⟩
  obtain ⟨_,_,a,c,_⟩ := reread (q.opened n (i+(m+1)))
  rw [register_site] at a
  rw [register_site,register_site] at c
  dsimp only
  rw [measured]
  refine ⟨a,?_⟩
  rw [writeTime,writeSite,
    show 13*q.cost+10+(26*i+11)+2=13*q.cost+10+(26*i+13) by omega,
    show q.place (i+(m+1))+(-18*i-7-(6*q.cost+6))-2=
      q.place (i+(m+1))+(-18*i-9-(6*q.cost+6)) by omega]
  exact c

theorem changed_site (q : Query) (n k i : Nat) (j : Int) :
    let m := i+(k+1)
    run (toggle (run (q.initial n m (q.target m)) (q.writeTime i)) (q.writeSite i))
      (q.elapsed m-q.writeTime i) (j-q.distance m)=
      start (changedNext (start (q.register n m) i)) k j := by
  let m := i+(k+1)
  let a := q.initial n m (q.target m)
  have b : q.register n m=fun u => run a (13*q.cost+10) (u-(6*q.cost+6)) :=
    funext (q.bank_site _)
  have e : change (q.register n m) i=fun z =>
      toggle (run a (q.writeTime i)) (q.writeSite i) (z-(6*q.cost+6)) := by
    funext z
    rw [change,toggle,b,translate,←run_add,toggle,writeTime,writeSite]
    simp only [show z= -18*i-7 ↔ z-(6*q.cost+6)= -18*i-7-(6*q.cost+6) by omega]
  change run (toggle (run a _) _) _ _=start (changedNext (start (q.register n m) i)) k j
  rw [aligned,e,translate,
    show q.elapsed m-q.writeTime i=15+26*k by unfold elapsed writeTime m;omega,
    show j-q.distance m=j-18*(i+(k+1:Int))-(6*q.cost+6) by unfold distance m;omega]

theorem reverses (q : Query) (n k i t : Nat) (l : n/2<4^k) (p : i<k) :
    detector.fires (run (q.edit n k (q.writeTime i) (q.writeSite i)) t) ↔
      q.writeTime i+t=q.date k ∧
      (decide (q.amount n=0) ^^ decide (n/2/4^i<2))=true := by
  obtain ⟨m,rfl⟩ : ∃ m, k=i+(m+1) := ⟨k-i-1,by omega⟩
  obtain ⟨u,_,b⟩ := Sign.switch (q.opened n (i+(m+1))) l
  have z : start (q.register n (i+(m+1))) (i+(m+1)) 0=decide (q.amount n=0) :=
    (q.law n _ (q.target _) l).2.2.2.1
  rw [z] at b
  rw [q.resume _ _ _ _ l (by unfold elapsed writeTime;omega)
    (by unfold writeSite writeTime offset;omega) (q.changed_site n m i) u t]
  apply and_congr_right
  intro _
  have xor : ∀ x y z : Bool, (x≠y ↔ z=true) →
      (x=true ↔ (y ^^ z)=true) := by decide
  exact xor _ _ _ (by rw [decide_eq_true_eq];exact b)

end Rule30.Two.Renewal.Sign.Query
