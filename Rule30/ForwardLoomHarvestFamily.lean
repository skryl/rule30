import Rule30.ForwardLoomHarvestResult

/-! Equal-length inputs with arbitrarily many earlier writes.
The first 0001 waits behind all of the free letters. -/
namespace Rule30.ForwardLoom.Harvest
open Seam Cycle

def copies (k : Nat) := List.replicate k true
def samples (k : Nat) (b : Bool) := copies k++[b]
def positive (k : Nat) := samples k true
def negative (k : Nat) := samples k false
def time (k : Nat) := 108+54*(k+1)
def target (k : Nat) := run (Harvest.input (Harvest.positive k)) (time k)

theorem many (k : Nat) : Visits (copies k) true k := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [copies,List.replicate_succ']
    exact ih.snoc (b:=true) rfl

theorem active (k : Nat) : Visits (Harvest.positive k) true (k+1) :=
  (many k).snoc (b:=true) rfl

theorem inactive (k : Nat) : Visits (Harvest.negative k) false k :=
  (many k).snoc (b:=false) rfl

theorem common (k : Nat) (b : Bool) :
    (samples k b).length=k+1 ∧
    visit (samples k b)=time k ∧
    Harvest.seed (Harvest.full (samples k b))=Harvest.seed (Harvest.full (Harvest.positive k)) ∧
    (text (Harvest.full (samples k b))).length=54*(k+5) := by
  rw [Harvest.raw]
  simp [visit,samples,copies,time,Harvest.seed,orientation,Harvest.full,Harvest.positive,blocks]

theorem firstPacket (k : Nat) (b : Bool) :
    let w := samples k b
    let s := Harvest.source w
    let t := Harvest.age w
    issued (after s (Harvest.steps w+3))=loop ∧
    (after s t).tape=records w++loop ∧
    returned (run (Harvest.input w) 76)=loop := by
  dsimp only
  rw [(ready _).same,entry,pile,List.append_nil,←records_train]
  obtain ⟨_,_,_,e⟩ := loaded (samples k b)
  exact ⟨initialIssue _,rfl,e⟩

theorem firstMark (k : Nat) :
    First (Harvest.source (Harvest.positive k)) (8*k+25) ∧
    firstGap (Harvest.input (Harvest.positive k)) (time k+26) ∧
    returned (run (target k) 14)=loop ∧ east (run (target k) 22)=loop ∧
    flag (run (target k) 26)=[true,true] ∧ Intervention (target k) := by
  have a := active k
  have e : (Harvest.positive k).length=k+1 := (common k true).1
  have t : visit (Harvest.positive k)=time k := (common k true).2.1
  have c : Harvest.readTime (Harvest.positive k) (Harvest.positive k) (k+1)+3=8*k+25 := by
    rw [Harvest.readTime,Harvest.age,Harvest.steps,Harvest.cost,e];omega
  obtain ⟨x,g,j⟩ := a.terminal
  obtain ⟨f,b,q⟩ := Harvest.marked g
  have l : time k=2*(54+27*(Harvest.positive k).length) := by rw [←t,visit];omega
  rw [←c,target,show time k+26=2*(54+27*(Harvest.positive k).length+13) by omega,l,j.eq]
  exact ⟨a.mark,(j.strike q).first,f,b,q.packet.2,veto g⟩

theorem controls (k : Nat) :
    let X := target k
    let Y := Harvest.input (Harvest.negative k)
    Cycle.Safe Y ∧ Cycle.Safe (Harvest.early X) ∧ Cycle.Safe (lateEdit X) ∧
    (∀j,returned (run (Harvest.early X) (94+(18*j+14)))=loop ∧
        returned (run (lateEdit X) (86+(18*j+14)))=loop) := by
  have r := (firstMark k).2.2.2.2.2
  exact ⟨(inactive k).silent.2.1,r.safeFirst.intact,r.safeSecond.intact,
    fun j => ⟨r.safeFirst.ordinary j,r.safeSecond.ordinary j⟩⟩

theorem previous {j k : Nat} (l : j<k) (b : Bool) :
    let w := samples k b
    let t := Harvest.age w+4*j
    let X := run (Harvest.input w) (108+54*j+22)
    returned X=loop ∧ returned X=issued (after (Harvest.source w) (t+1)) := by
  let v := copies (k-j-1)++[b]
  have e : samples k b=copies j++true::v := by
    have t : List.replicate k true=List.replicate j true++true::List.replicate (k-j-1) true := by
      have add (a b : Nat) : List.replicate (a+b) true=List.replicate a true++List.replicate b true := by
        induction a with
        | zero => simp
        | succ a ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
      rw [←List.replicate_succ,←add,show j+(k-j-1+1)=k by omega]
    rw [samples,copies,t,List.append_assoc,List.cons_append]
    rfl
  obtain ⟨h,g⟩ := (many j).emit true v
  have m := h.2.2 rfl
  have y := h.2.1
  have z := h.1
  simp only [east,List.cons.injEq,and_true] at m
  rw [output,z,m.1] at y g
  have a : second (copies j)=108+54*j+22 := by simp [second,visit,copies]
  have d : Harvest.cost (copies j) j=4*j := by rw [Harvest.cost,copies,List.length_replicate];omega
  rw [a] at y
  rw [a,Harvest.readTime,d,←Seam.combine] at g
  dsimp only
  rw [e]
  exact ⟨y,g⟩

end Rule30.ForwardLoom.Harvest
