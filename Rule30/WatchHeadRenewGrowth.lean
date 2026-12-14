import Rule30.WatchHeadRenewChoice

/-!
The receiver writes its decision after a further 4+256d operations.
Both numerical balances keep growing. At the instant of the write
the port sends a new NOR from the same two rays.
-/
namespace Rule30.HeadRenew.Input
open HeadCascade (nor Written equal)
open HeadCompare (writeX)
open HeadBalances (Counts)
open HeadSplit (odd)

variable (c : Input)

def finish := 8+(1+c.time+10)
def later := 1+64*c.d

theorem times :
    c.finish=41+2048*c.d ∧ c.finish=8+32*c.later+1 := by
  simp [finish,later,time,HeadCascade.flight,HeadCascade.base]
  omega

theorem old (p : Bool) : (c.counts p).a≠(c.counts p).b := by
  simp [counts];omega

theorem update :
    let s := c.counts c.q
    let old := unpack c.seed (lower s) (upper s)
    let new := unpack (run c.seed 8) (lower s-8) (upper s+8)
    old.1≠old.2.1 ∧
    (if old.2.2 then new.1=old.1 ∧ new.2.1=old.2.1+1
     else new.1=old.1+1 ∧ new.2.1=old.2.1) ∧
    decide (new.1=new.2.1)=c.answer c.q := by
  dsimp only
  rw [←(move _).1,←(move _).2.2,c.initial.read,c.initial.step.read]
  refine ⟨c.old c.q,?_,rfl⟩
  cases e : (c.counts c.q).q <;> simp [Counts.next,e]

/-- Any first return with an address p, including the unedited run.
After each further four operations the port and the equality have
returned while each amount has increased by two. -/
theorem growing {v : Row} {p : Bool} (h : Holds v (c.counts p).next) (m : Nat) :
    let s := (c.counts p).next.iterate (2*(2*m))
    let w := run v (32*m)
    Holds w s ∧ s.a=c.uVal p+2*m ∧ s.b=c.dVal p+2*m ∧
    decide (s.a=s.b)=c.answer p ∧ Port w (c.source-1+32*m) p p (!p) := by
  let t := (c.counts p).next
  have u := h.always (2*(2*m))
  rw [show 8*(2*(2*m))=32*m by omega] at u
  obtain ⟨a,b,q,_⟩ := t.together (2*m)
  dsimp only
  refine ⟨u,a,b,?_,?_⟩
  · rw [a,b]
    simp only [Nat.add_right_cancel_iff]
    rfl
  have top := (HeadRenew.positions t (2*(2*m))).2
  have loc : base (t.iterate (2*(2*m)))=c.source-1+32*m := by
    rw [base,top,show t=(c.counts p).next from rfl,(move _).2.2,(c.positions p).2.1]
    omega
  have parity (n : Nat) : odd (n+2*m)=odd n := by simp [odd]
  have z := u.port
  rw [loc,a,b,q,parity,parity,(c.parity p).2.2.1,(c.parity p).2.2.2] at z
  exact z

theorem synchronize {v : Row} {p : Bool}
    (h : Holds v (c.counts p).next) (r : c.Ready v p p (!p)) :
    let s := (c.counts p).next.iterate (2*(2*c.later))
    let w := run v (32*c.later)
    let a := decide (s.a=s.b)
    Holds w s ∧ s.a=c.uVal p+2*c.later ∧ s.b=c.dVal p+2*c.later ∧
    a=c.answer p ∧ step w (c.source+32*c.later)=nor p p ∧
    Written (step w) (-7) (writeX c.k a) a := by
  obtain ⟨g,b,d,e,z⟩ := c.growing h c.later
  dsimp only
  refine ⟨g,b,d,e,?_,?_⟩
  · have a := z.emit
    rwa [show c.source-1+32*c.later+1=c.source+32*c.later by omega] at a
  have a := r.write
  dsimp only at a
  have t := c.times.2
  unfold finish at t
  rw [(c.result p).1,show 1+c.time+10=32*c.later+1 by omega,run_add] at a
  rw [e]
  exact a

theorem synchronized :
    let s := (c.counts c.q).next.iterate (2*(2*c.later))
    let a := decide (s.a=s.b)
    Holds (run c.seed (c.finish-1)) s ∧
    s.a=c.uVal c.q+2*c.later ∧ s.b=c.dVal c.q+2*c.later ∧
    a=c.answer c.q ∧ run c.seed c.finish (c.source+32*c.later)=nor c.q c.q ∧
    Written (run c.seed c.finish) (-7) (writeX c.k a) a := by
  rw [c.times.2,Nat.add_sub_cancel,run_add _ 8 (32*c.later),run_add _ (8+32*c.later) 1,
    run_add _ 8 (32*c.later)]
  exact c.synchronize c.initial.step c.ready

theorem late (p : Bool) :
    let v := step (c.setting p)
    let a := c.answer p
    run v (1+c.time) 0=(!a) ∧
    Written (run v (1+c.time+10)) (-7) (writeX c.k a) a ∧
    ∀ m, Holds (run v (8*m)) ((c.counts p).next.iterate m) := by
  obtain ⟨h,g⟩ := c.switch p
  dsimp only
  rw [←(c.result p).1]
  exact ⟨g.control.read.2,g.write,h.always⟩

end Rule30.HeadRenew.Input
