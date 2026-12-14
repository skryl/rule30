import Rule30.WatchHeadCascadeOpen

/-!
Two conditional decisions on complete amounts, in one orbit.
The initial balance update adds one to B while preserving A.
Equality chooses which of U and V to change. Comparing the new
U and V determines the next record write.
-/
namespace Rule30.HeadCascade.Input
open HeadCompare (writeX change replace)
open HeadBalances (Holds)

variable (c : Input)

def first := c.counts.equal
def second := equal c.u c.d (writeX c.x c.first) c.first
def secondTime := c.beginTime+11+flight true c.d

theorem values :
    let old := HeadBalances.observe c.seed c.counts.prior.left (c.counts.prior.right+5)
    let new := HeadBalances.observe (run c.seed 512) c.counts.now.left (c.counts.now.right+5)
    old.a=2*(c.delay+c.u)+1 ∧ new.a=old.a ∧ old.b+1=new.b ∧
    new.b=new.a+c.gap ∧ decide (old.a=old.b)=decide (c.gap=1) ∧
    decide (new.a=new.b)=c.first := by
  dsimp only
  rw [c.initial.read.2.2,c.active.read.2.2,c.counts.previous_equal,c.counts.current_equal]
  refine ⟨rfl,rfl,?_,rfl,rfl,rfl⟩
  change c.counts.b-1+1=c.counts.b
  have u := c.dimensions
  omega

theorem growing (m : Nat) :
    let s := c.counts.now.iterate (2*m)
    Holds (run c.seed (512+1024*m)) s ∧ s.a=c.counts.a+m ∧ s.b=c.counts.b+m := by
  have a := c.counts.unbounded m
  dsimp only
  rw [run_add,show 1024*m=512*(2*m) by omega]
  exact ⟨c.active.always _,a.1,a.2.1⟩

theorem compare : c.first=decide (c.gap=0) ∧
    c.second=(decide (c.u=c.d) && c.x && !c.first) :=
  ⟨rfl,updated ..⟩

theorem balances_read (radius : Nat) (enough : flight true c.u+3≤radius) :
    observe (run c.seed c.beginTime) 1024 radius 11=balances c.u c.d c.x false ∧
    observe (run c.seed (c.beginTime+10)) 1024 radius 1=
      balances c.u c.d (writeX c.x c.first) c.first := by
  rw [run_add]
  exact ⟨c.opened.encoded.decode _ enough,c.opened.update.encoded.decode _ enough⟩

theorem next_gate :
    Gate (run c.seed c.secondTime) 1007 c.k c.second := by
  have u := c.opened.again
  rw [←run_add,←Nat.add_assoc] at u
  exact u

theorem compute (radius : Nat) (enough : flight true c.u+3≤radius) :
    let old := observe (run c.seed c.beginTime) 1024 radius 11
    let new := observe (run c.seed (c.beginTime+10)) 1024 radius 1
    let r := decide (new.1=new.2)
    (if c.first then new.1=old.1 ∧ new.2+1=old.2
     else new.2=old.2 ∧
       (if c.x then new.1+1=old.1 else new.1=old.1+1)) ∧
    run c.seed c.secondTime 1024=(!r) ∧
    Written (run c.seed (c.secondTime+10)) 1017 (writeX c.k r) r := by
  obtain ⟨a,b⟩ := c.balances_read radius enough
  dsimp only
  rw [a,b,run_add _ c.secondTime 10]
  exact ⟨adjustment ..,c.next_gate.read.2,c.next_gate.write⟩

theorem stored (a b : Bool) :
    let v := replace (run c.seed (c.beginTime+10)) (right 1024 c.u-1) a b
    Updated v 1024 c.u c.d a b c.k ∧
    Written (run v (1+flight true c.d+10)) 1017
      (writeX c.k (equal c.u c.d a b)) (equal c.u c.d a b) := by
  rw [run_add]
  have h := c.opened.update.patch a b
  exact ⟨h,h.written⟩

theorem control (p : Bool) :
    let v := change (run c.seed c.beginTime) c.gateSite p
    let q := equal c.u c.d (writeX c.x p) p
    Opened v 1024 c.u c.d c.x c.k p ∧
    Written (run v (11+flight true c.d+10)) 1017 (writeX c.k q) q :=
  ⟨c.opened.switch p,(c.opened.switch p).written⟩

/-- On equal lengths, changing only the physical B just written
changes both subsequent addresses. -/
theorem through (h : c.gap=0) (a : c.u=c.d) (b : c.x=true) (p : Bool) :
    let v := HeadSplit.put (run c.seed 512) (c.counts.now.right-15) p
    let w := run v c.time
    Updated (run w 10) 1024 c.u c.d p p c.k ∧
    Written (run w (11+flight true c.d+10)) 1017 (writeX c.k (!p)) (!p) := by
  have f := c.edited h p
  have l := f.update
  have r := f.written
  have t : writeX c.x p=p := by rw [b];cases p <;> rfl
  rw [t] at l
  dsimp only at r
  rw [updated,a,b] at r
  simp only [decide_true,Bool.true_and] at r
  exact ⟨l,r⟩

theorem fresh :
    let j := c.counts.now.right-15
    let b := HeadSplit.odd c.counts.b
    c.seed (j-512)=(!b) ∧ run c.seed 512 j=b := by
  have pre := (HeadBalances.Form.port c.initial).read.2.2.1
  have post := (HeadBalances.Form.port c.active).read.2.2.1
  rw [PhaseReader.atSite,c.counts.prior_positions.2,c.counts.prior_bits] at pre
  dsimp only
  rw [show c.counts.now.right-15-512=c.counts.now.right-512+(-15) by omega,pre]
  constructor
  · simp [HeadBalances.Bits.prior,HeadCompare.Case.now,HeadBalances.Counts.bits]
  exact post

/-- The second pair of records and the upper counts are valid on
exactly the same physical row. -/
theorem synchronized :
    let m := 1+2*(c.delay+c.d)
    let s := c.counts.now.iterate (2*m)
    let v := run c.seed (c.secondTime+10)
    Holds v s ∧ s.a=c.counts.a+m ∧ s.b=c.counts.b+m ∧
    Written v 1017 (writeX c.k c.second) c.second := by
  dsimp only
  have a := c.growing (1+2*(c.delay+c.d))
  have e : 512+1024*(1+2*(c.delay+c.d))=c.secondTime+10 := by
    simp [secondTime,beginTime,time,flight,base]
    omega
  dsimp only at a
  rw [e] at a
  exact ⟨a.1,a.2.1,a.2.2,by rw [run_add];exact c.next_gate.write⟩

end Rule30.HeadCascade.Input
