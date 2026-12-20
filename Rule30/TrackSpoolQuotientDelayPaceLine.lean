import Rule30.TrackSpoolQuotientDelayPace

/-!
A row for arbitrary weighted data. Installing another section never
requires the unknown arrival time or any of the previous data bits.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace
open HiddenFollow.Phase
open Ruler (frame)

def width (v : Code) := 8649*v.length+6177*bound v
def shift (v : Code) := 61*v.length+45*bound v
def base (v : Code) := 6467*v.length+4613*bound v
def cost (v : Code) := base v+34*(bound v-sum v)

def addSlot (x : Row) (j : Int) (p k : Nat) (b : Bool) :=
  fill (Tally.patch x (j-2472) (p+16) (.sample::line k)) j p b

def mount (x : Row) (j : Int) (p : Nat) : Code → Row
  | [] => x
  | (k,b)::v => addSlot (mount x (j-↑(space k)) (p+phase k) v) j p k b

theorem clear (x : Row) (j : Int) (p k : Nat) (b : Bool) (i : Int)
    (l : i<j-↑(space k)) : addSlot x j p k b i=x i := by
  unfold space at l
  rw [addSlot,fill,if_neg (by omega)]
  apply Tally.untouched
  rw [Tally.width,length,show Tally.Section.sample.size=1194 by rfl]
  omega

theorem cons (k : Nat) (b : Bool) (v : Code) :
    width ((k,b)::v)=space k+width v ∧
    shift ((k,b)::v)=phase k+shift v ∧ cost ((k,b)::v)=period k b+cost v := by
  have f := fit v
  unfold cost width shift base space phase period fast
  rw [List.length_cons,bound,sum]
  cases b <;> simp <;> omega

theorem west (x : Row) (j : Int) (p : Nat) (v : Code) (i : Int)
    (l : i<j-↑(width v)) : mount x j p v i=x i := by
  induction v generalizing j p with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨k,b⟩ := a
    rw [(cons k b v).1] at l
    rw [mount,clear _ _ _ _ _ i (by omega)]
    exact ih _ _ (by omega)

def Ready (x z : Row) (j : Int) (p : Nat) (v : Code) :=
  ∀i,i<j → x i=mount z j p v i

variable {x z : Row} {j : Int} {p t k : Nat} {b : Bool} {u v : Code}

theorem Ready.openSlot (a : Ready x z j p ((k,b)::v)) :
    Slot x j p k b ∧ Ready x z (j-↑(space k)) (p+phase k) v := by
  let y := mount z (j-↑(space k)) (p+phase k) v
  have eq (i : Int) (l : i<j) : x i=addSlot y j p k b i := a i l
  refine ⟨⟨?_,(Tally.installed y _ _ _).congr ?_⟩,?_⟩
  · intro n l
    rw [eq _ (by omega)]
    exact filled _ _ _ _ n l
  · intro i l
    rw [eq _ (by omega),addSlot,fill,if_neg (by omega)]
  · intro i l
    rw [eq _ (by omega),clear _ _ _ _ _ _ l]

theorem split (h : Pulse x j p t) (a : Ready x z j p (u++v)) :
    Pulse x (j-↑(width u)) (p+shift u) (t+cost u) ∧
    Ready x z (j-↑(width u)) (p+shift u) v := by
  induction u generalizing j p t with
  | nil =>
    simpa [width,shift,cost,base,bound,sum] using And.intro h a
  | cons e u ih =>
    obtain ⟨k,b⟩ := e
    rw [List.cons_append] at a
    obtain ⟨f,g⟩ := a.openSlot
    obtain ⟨w,r,s⟩ := cons k b u
    rw [w,r,s,show j-↑(space k+width u:Nat)=j-↑(space k)-↑(width u) by omega,
      ←Nat.add_assoc,←Nat.add_assoc]
    exact ih (advance h f) g

theorem display (h : Pulse x j p t) (a : Ready x z j p (u++(k,b)::v)) :
    let i := j-↑(width u)
    let r := t+cost u
    frame x (r+905) (i-1210)=b ∧ frame x (r+1854) (i-2472)=(!b) ∧
    frame x (r+3247) (i-4341)=b := by
  obtain ⟨e,f⟩ := split h a
  have d := f.openSlot.1
  exact ⟨(read e d.1).1,(read e d.1).2,raw e d⟩

end Rule30.TrackSpool.Quotient.Delay.Pace
