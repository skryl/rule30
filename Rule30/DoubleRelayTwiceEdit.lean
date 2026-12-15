import Rule30.DoubleRelayTwiceBank
import Rule30.TwoFiveHandoff

/-!
With one unit in the source the first debit clears every digit.
Changing the first result of any one digit prevents the second
underflow and leaves the complete continuation usable.
-/
namespace Rule30.Two.Feedback.Five.Twice
open Control Recurrent

def tick (i : Nat) := 156*i+3
def site (i : Nat) : Int := 2-72*i
def switched (x : Row) (i : Nat) := toggle (run x (tick i)) (site i)

theorem liveSite (i : Nat) : -(tick i:Int)≤site i := by unfold tick site;omega

variable {x y : Row} {q : Bool} {i k : Nat}

theorem entry (v : Bank x q.toNat (k+1) y q true) :
    middle x=false ∧ Bank (advance x) 0 k y false true := by
  have h := v.first.two.2.1
  have a := v.next
  cases q <;> simp [bit] at h a <;> rw [h] at a <;> exact ⟨h,a⟩

theorem reach (v : Bank x q.toNat (i+k) y q true) :
    ∃ b : Bool, Bank (visit x i) b.toNat k y b true := by
  induction i generalizing x q with
  | zero => rw [Nat.zero_add] at v;rw [visit,Nat.mul_zero,frame_zero];exact ⟨q,v⟩
  | succ i ih =>
    rw [show i+1+k=i+k+1 by omega] at v
    rw [visitStep]
    exact ih (q:=false) (entry v).2

theorem divert (v : Bank x q.toNat (k+1) y q true) :
    middle x=false ∧ closed x=true ∧ Ruler.frame (change x true) 1 18=false ∧
    Held (visit (altered x true) k) y (flags false false) := by
  obtain ⟨u,s⟩ := v.first.force true
  have h : Bank (altered x true) 0 k y false false := by
    cases q <;> exact s
  have b := (h.twice (Nat.pow_pos (by decide))).2.2.2
  have e := (entry v).1
  exact ⟨e,by rw [v.first.two.2.2.2.2,e];rfl,u,b⟩

theorem editRow (h : middle (visit x i)=false) :
    OutPort.Reuse.put (run (visit x i) 3) 2 true=fun j => switched x i (j-72*i) := by
  have e : visit x i=fun j => run x (156*i) (j-72*i) := funext (visitSite x i)
  have m := (physical (visit x i)).2.1.symm.trans h
  rw [e,translate,←run_add] at m
  funext j
  unfold OutPort.Reuse.put switched toggle tick site
  rw [e,translate,←run_add]
  by_cases a : j=2
  · subst j;rw [if_pos rfl,if_pos rfl,m];rfl
  rw [if_neg a,if_neg (by omega)]

theorem editedArrival (h : middle (visit x i)=false) (r : Nat) :
    Handoff.arrival (12*(i+(r+1))) (tick i) (switched x i)=
      visit (altered (visit x i) true) r := by
  have a : altered (visit x i) true=
      fun j => run (switched x i) 153 (j-(72+72*i)) := by
    funext j
    rw [physicalEdit,editRow h,translate]
    congr 1;omega
  funext j
  rw [Handoff.arrival,visitSite,a,translate,←run_add,tick]
  congr 1 <;> omega

/-- The one changed cell is a data cell in the middle of the two
writes. The outgoing packet is measured at the ordinary handoff date. -/
theorem pivot (v : Bank x 1 k y true true) (l : i<k) :
    middle (visit x i)=false ∧ closed (visit x i)=true ∧
    Ruler.frame (change (visit x i) true) 1 18=false ∧
    Held (Handoff.arrival (12*k) (tick i) (switched x i)) y (flags false false) := by
  let r := k-i-1
  have e : k=i+(r+1) := by unfold r;omega
  rw [e] at v ⊢
  obtain ⟨_,p⟩ := reach (q:=true) (i:=i) v
  obtain ⟨a,b,c,f⟩ := divert p
  rw [editedArrival a]
  exact ⟨a,b,c,f⟩

end Rule30.Two.Feedback.Five.Twice
