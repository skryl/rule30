import Rule30.TrackPointerArm

namespace Rule30.TrackPointer
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle

/-- With no write the third hit completes the command. Otherwise
the origin waits for an acknowledgement emitted by the timer. -/
def Wait (p : Nat → Int) (a c : Nat) (v : Word) (t : Nat) (e : Bool) :=
  if v=[] then t=c ∧ (e=true ↔ Record p (choice p a c))
  else c<t ∧ Timer p (trips v) a c t ∧ e=false

variable {P : CTS.Program} {p : Nat → Int} {s t z a c : Nat}

def Cycle (p : Nat → Int) (s : Nat) (q : State P) (t : Nat) (r : State P) :=
  q.stop=false ∧ r.phase=turn (P:=P) q.phase ∧
  ∃a c,Scan p s q.mark a c ∧ (Record p a → head p a c=true) ∧ r.mark=later p a c ∧
    Wait p a c (update p a c q) t r.stop

theorem Wait.unique {v : Word} {e f : Bool} (g : Wait p a c v t e)
    (l : Wait p a c v z f) : t=z ∧ e=f := by
  unfold Wait at *
  split at g <;> rename_i h
  · rw [if_pos h] at l
    exact ⟨g.1.trans l.1.symm,by cases e <;> cases f <;> simp_all⟩
  rw [if_neg h] at l
  exact ⟨g.2.1.unique l.2.1,g.2.2.trans l.2.2.symm⟩

theorem Cycle.progress {q r : State P} (e : Cycle p s q t r) : s<t := by
  obtain ⟨_,_,a,c,⟨x,b,y,v⟩,_,_,g⟩ := e
  have l := x.1
  have u := y.1
  have a := v.1
  unfold Wait at g
  split at g <;> omega

theorem Cycle.unique {q r u : State P} (e : Cycle p s q t r) (f : Cycle p s q z u) :
    t=z ∧ r=u := by
  obtain ⟨_,i,a,c,h,_,m,g⟩ := e
  obtain ⟨_,j,b,d,k,_,n,l⟩ := f
  obtain ⟨rfl,rfl⟩ := h.unique k
  obtain ⟨x,y⟩ := g.unique l
  refine ⟨x,?_⟩
  cases r;cases u
  simp only at i j m n y
  congr <;> first | exact i.trans j.symm | exact m.trans n.symm | exact y

end Rule30.TrackPointer
