import Rule30.TrackSpoolQuotientDelay

/-!
A finite stream of arbitrary weights and data. An arrival records both
the edge and every earlier idle pair, so the following unchanged plates
respond correctly to every possible prefix sum.
-/
namespace Rule30.TrackSpool.Quotient.Delay
open HiddenFollow.Phase hiding span
open Ruler (frame)

abbrev Code := List (Nat × Bool)

def width : Code → Nat
  | [] => 0
  | (k,_)::v => space k + width v
def shift : Code → Nat
  | [] => 0
  | (k,_)::v => phase k + shift v
def base : Code → Nat
  | [] => 0
  | (k,_)::v => fast k + base v
def bound : Code → Nat
  | [] => 0
  | (k,_)::v => k + bound v
def sum : Code → Nat
  | [] => 0
  | (k,b)::v => (if b then k else 0) + sum v
def cost (v : Code) := base v+3060*(bound v-sum v)

def Placed (x : Row) (j : Int) (p : Nat) : Code → Prop
  | [] => True
  | (k,b)::v => Slot x j p k b ∧ Placed x (j-↑(space k)) (p+phase k) v

variable {x y : Row} {j : Int} {p t k : Nat} {b : Bool} {u v : Code}

theorem fit (v : Code) : sum v≤bound v := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons a v ih =>
    obtain ⟨k,b⟩ := a
    rw [sum,bound]
    split <;> omega

theorem metrics (v : Code) :
    width v=8649*v.length+555930*bound v ∧
    shift v=61*v.length+4050*bound v ∧ base v=6467*v.length+415170*bound v := by
  induction v with
  | nil => decide
  | cons a v ih =>
    obtain ⟨k,b⟩ := a
    rw [width,shift,base,List.length_cons,bound]
    unfold space phase fast
    exact ⟨by omega,by omega,by omega⟩

theorem cons (k : Nat) (b : Bool) (v : Code) : cost ((k,b)::v)=period k b+cost v := by
  have f := fit v
  rw [cost,base,bound,sum,period,cost]
  cases b <;> simp <;> omega

theorem add (u v : Code) :
    width (u++v)=width u+width v ∧ shift (u++v)=shift u+shift v ∧
    base (u++v)=base u+base v ∧ bound (u++v)=bound u+bound v ∧
    sum (u++v)=sum u+sum v ∧ cost (u++v)=cost u+cost v := by
  induction u with
  | nil => simp [cost,width,shift,base,bound,sum]
  | cons a u ih =>
    obtain ⟨k,b⟩ := a
    obtain ⟨a,c,d,e,f,g⟩ := ih
    simp only [List.cons_append,width,shift,base,bound,sum,cons,a,c,d,e,f,g,Nat.add_assoc,
      and_self]

theorem Placed.cut (h : Placed x j p (u++v)) :
    Placed x j p u ∧ Placed x (j-↑(width u)) (p+shift u) v := by
  induction u generalizing j p with
  | nil => simpa [Placed,width,shift]
  | cons a u ih =>
    obtain ⟨k,b⟩ := a
    rw [List.cons_append,Placed] at h
    obtain ⟨e,f⟩ := ih h.2
    rw [Placed,width,shift,
      show j-↑(space k+width u:Nat)=j-↑(space k)-↑(width u) by omega,←Nat.add_assoc]
    exact ⟨⟨h.1,e⟩,f⟩

theorem onward (h : Pulse x j p t) (s : Placed x j p v) :
    Pulse x (j-↑(width v)) (p+shift v) (t+cost v) := by
  induction v generalizing j p t with
  | nil => simpa [width,shift,cost,base,bound,sum]
  | cons a v ih =>
    obtain ⟨k,b⟩ := a
    rw [Placed] at s
    rw [cons,width,shift,show j-↑(space k+width v:Nat)=j-↑(space k)-↑(width v) by omega,
      ←Nat.add_assoc,←Nat.add_assoc]
    exact ih (advance h s.1) s.2

theorem split (h : Pulse x j p t) (s : Placed x j p (u++v)) :
    Pulse x (j-↑(width u)) (p+shift u) (t+cost u) ∧
    Placed x (j-↑(width u)) (p+shift u) v :=
  ⟨onward h s.cut.1,s.cut.2⟩

theorem display (h : Pulse x j p t) (s : Placed x j p (u++(k,b)::v)) :
    let i := j-↑(width u)
    let a := t+cost u
    frame x (a+905) (i-1210)=b ∧ frame x (a+1854) (i-2472)=(!b) ∧
    frame x (a+3247) (i-4341)=b := by
  obtain ⟨e,f⟩ := split h s
  rw [Placed] at f
  exact ⟨(read e f.1.1).1,(read e f.1.1).2,raw e f.1⟩

end Rule30.TrackSpool.Quotient.Delay
