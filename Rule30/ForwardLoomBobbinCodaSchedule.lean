import Rule30.ForwardLoomBobbinRecover
import Rule30.ForwardLoomBobbinExit

/-! Run the two-bit counter to a scheduled final reading. A single
compiled suffix changes phase at exactly the selected sweep and
then leaves the arbitrary decoder block. Its length is cubic in
the number of rounds and linear in the decoder. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter.Coda
open HiddenTile.Ivy.Fifo (Word line)
open Exit (entry index nextIndex rounds gap)
set_option Elab.async false

def inputs : Index → Nat → Tape
  | _,0 => [1]
  | i,r+1 => phi i::inputs (i+1) r

def outputs : Index → Nat → Tape
  | _,0 => [4]
  | i,r+1 => entry (i+1) r::outputs (i+1) r

theorem lengths (i : Index) (r : Nat) :
    (inputs i r).length=r+1 ∧ (outputs i r).length=r+1 := by
  induction r generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ r ih =>
    rw [inputs,outputs,List.length_cons,List.length_cons,(ih _).1,(ih _).2]
    exact ⟨rfl,rfl⟩

def stock (n : Nat) (u : Tape) : Nat → Tape
  | 0 => Recover.code (inputs 0 (rounds n)) (outputs 0 (rounds n)) u
  | m+1 => (send (phi (index m)) (stock n u m)).ones

def raw (n : Nat) (u : Tape) (a : Bool) := cell 0 true (a,true) ++ children (stock n u 0)
def date (n : Nat) (u : Tape) : Nat → Nat
  | 0 => 0
  | m+1 => date n u m+(size (gap m)+(children (stock n u m)).length)

theorem ready (n : Nat) (u : Tape) (m : Nat) (h : m≤rounds n) :
    Drift.Sends (inputs (index m) (rounds n-m)) (stock n u m)
      (outputs (index m) (rounds n-m)) u := by
  induction m with
  | zero =>
    have e := lengths 0 (rounds n)
    exact Recover.realizes _ _ _ (e.1.trans e.2.symm)
  | succ m ih =>
    have e := ih (by omega)
    rw [show rounds n-m=rounds n-(m+1)+1 by omega,
      inputs,outputs,Drift.Sends,Action.act,Action.below,List.cons.injEq] at e
    rw [stock,nextIndex]
    exact ⟨e.1.2,e.2⟩

theorem next (n : Nat) (u : Tape) (m : Nat) (h : m+1≤rounds n) :
    Part (phi (index m)) (children (stock n u m))
      (entry (index (m+1)) (rounds n-(m+1))) (children (stock n u (m+1))) := by
  have e := (ready n u m (by omega)).1
  rw [show rounds n-m=rounds n-(m+1)+1 by omega,inputs,outputs,
    Action.act,List.cons.injEq] at e
  rw [stock,nextIndex]
  exact ⟨e.1,rfl⟩

theorem final (n : Nat) (u : Tape) : send 1 (stock n u (rounds n))=⟨4,u⟩ := by
  have e := ready n u (rounds n) (Nat.le_refl _)
  rw [Nat.sub_self,inputs,outputs,Drift.Sends,Action.act,Action.below,Action.below,
    List.cons.injEq] at e
  have f (s : State) (a : s.write=4) (b : s.ones=u) : s=⟨4,u⟩ := by
    rw [←a,←b]
  exact f _ e.1.1 e.2

theorem runs (n : Nat) (u : Tape) (a : Bool) (m : Nat) (h : m≤rounds n) :
    let w := raw n u a
    let t := date n u m
    stamp w m=t ∧ phase t=entry (index m) (rounds n-m) ∧
    line source w t=cell (index m) (gap m) (a,true) ++ children (stock n u m) := by
  dsimp only
  induction m with
  | zero =>
    rw [entry,if_neg (by unfold rounds;omega)]
    exact ⟨rfl,rfl,rfl⟩
  | succ m ih =>
    obtain ⟨t,p,v⟩ := ih (by omega)
    rw [entry,if_neg (by omega)] at p
    have z := ((changes (index m) (gap m) (a,true)).join (next n u m h)).whole p v
    rw [List.length_append,cellLength,←nextIndex] at z
    refine ⟨?_,z⟩
    rw [stamp,t,v,List.length_append,cellLength,date]

theorem fourth (n : Nat) (u : Tape) (a : Bool) :
    let t := date n u (rounds n)
    let w := raw n u a
    stamp w (rounds n)=t ∧ phase t=1 ∧
      line source w t=cell 0 false (a,true) ++ children (stock n u (rounds n)) := by
  have e := runs n u a (rounds n) (Nat.le_refl _)
  rw [Exit.wrap,Nat.sub_self,show gap (rounds n)=false by simp [gap,rounds];omega] at e
  exact e

theorem span_size (w : Tape) : span w≤5*w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons r w ih =>
    rw [span,List.length_cons]
    split <;> omega

theorem raw_size (n : Nat) (u : Tape) (a : Bool) :
    (raw n u a).length≤15320+300*(2*(n+1)+1)^3+25*u.length := by
  have e := lengths 0 (rounds n)
  have d := Recover.cost _ _ u (e.1.trans e.2.symm)
  rw [e.1,show (rounds n+1+1)/2=2*(n+1)+1 by unfold rounds;omega] at d
  have b := span_size (stock n u 0)
  rw [raw,List.length_append,cellLength,rawLength,show size true=15320 by rfl]
  rw [stock] at b ⊢
  omega

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter.Coda
