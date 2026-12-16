import Rule30.TrackNeedleHead

namespace Rule30.TrackNeedle
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000

structure State (P : CTS.Program) where
  phase : Fin P.size
  mark : Int
  stop : Bool

def turn {P : CTS.Program} (i : Fin P.size) : Fin P.size :=
  ⟨(i.val+1)%P.size,Nat.mod_lt _ P.positive⟩

def update (p : Nat → Int) (a c : Nat) {P : CTS.Program} (q : State P) :=
  if head p a c then P.rules q.phase else []

/-- The provisional cursor runs from the first scan tick. At the third
tick it is discarded unless a nonempty rule is required. -/
def Settle (p : Nat → Int) (a c : Nat) (v : Word) (t : Nat) (e : Bool) :=
  if v=[] then t=c ∧ (e=true ↔ Record p (choice p a c))
  else c<t ∧ Flight p (body v/2) a t ∧ e=false

variable {P : CTS.Program} {p : Nat → Int} {s t z a c : Nat}

def Move (p : Nat → Int) (s : Nat) (q : State P) (t : Nat) (r : State P) :=
  q.stop=false ∧ r.phase=turn (P:=P) q.phase ∧
  ∃a c,Scan p s q.mark a c ∧ r.mark=later p a c ∧
    Settle p a c (update p a c q) t r.stop

theorem Settle.unique {v : Word} {e f : Bool} (g : Settle p a c v t e)
    (l : Settle p a c v z f) : t=z ∧ e=f := by
  unfold Settle at *
  split at g <;> rename_i h
  · rw [if_pos h] at l
    exact ⟨g.1.trans l.1.symm,by cases e <;> cases f <;> simp_all⟩
  rw [if_neg h] at l
  exact ⟨g.2.1.unique l.2.1,g.2.2.trans l.2.2.symm⟩

theorem Move.progress {q r : State P} (e : Move p s q t r) : s<t := by
  obtain ⟨_,_,a,c,⟨x,b,y,v⟩,_,g⟩ := e
  have l := x.1
  have u := y.1
  have a := v.1
  unfold Settle at g
  split at g <;> omega

theorem Move.unique {q r u : State P} (e : Move p s q t r) (f : Move p s q z u) :
    t=z ∧ r=u := by
  obtain ⟨_,i,a,c,h,m,g⟩ := e
  obtain ⟨_,j,b,d,k,n,l⟩ := f
  obtain ⟨rfl,rfl⟩ := h.unique k
  obtain ⟨x,y⟩ := g.unique l
  refine ⟨x,?_⟩
  cases r;cases u
  simp only at i j m n y
  congr <;> first | exact i.trans j.symm | exact m.trans n.symm | exact y

end Rule30.TrackNeedle
