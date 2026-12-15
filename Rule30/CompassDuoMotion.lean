import Rule30.CompassDuoFront

/-!
The third hand has five ordinary speeds during reads. A saved
bit remembers whether the previous main read ended with a charged
duplicate. Another bit distinguishes the first step in each leg.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Duo

open Queue (budget)
open ForwardRhythm (Hit Read width)
open ForwardBounce (Desk)
open ForwardWitness (walk across)

def west (m first : Bool) : Bank := ⟨0,0,if !m && first then 1 else 0⟩

def east (m correct : Bool) : Bank := ⟨-1,8,if m then 21 else if correct then 23 else 24⟩

def velocity (d : Nat) (m : Bool) (a : Desk) (e : Hit) (t : Nat) :=
  if t<walk a e then west m (decide (t=0))
  else if t<across d a e then east m (decide (t=walk a e ∧ 0<t))
  else ⟨32,-32,-96⟩

variable {d n t : Nat} {a : Desk} {e : Hit}

theorem legal (d : Nat) (m : Bool) (a : Desk) (e : Hit) (t : Nat) :
    speed d (velocity d m a e t) := by
  rw [velocity]
  split
  · cases m <;> cases decide (t=0) <;> apply normal <;> decide
  split
  · cases m <;> cases decide (t=walk a e ∧ 0<t) <;> apply normal <;> decide
  apply normal <;> decide

theorem step (f : Read d a (width d n) e) (m : Bool) (t : Nat) :
    shift (front d m a (width d n) e t) (velocity d m a e t) 1=
      front d m a (width d n) e (t+1) := by
  obtain ⟨k,l,_⟩ := lengths f
  have p := ForwardWitness.long_pos f
  have h : walk a e<across d a e := by unfold across;omega
  simp only [front,velocity]
  by_cases u : t<walk a e
  · rw [if_pos u,if_pos (by omega : t≤walk a e),if_pos (by omega : t+1≤walk a e)]
    cases m <;> cases t <;> simp [shift,seek,clock,west]
  rw [if_neg u,if_neg (by omega : ¬t+1≤walk a e)]
  by_cases i : t<across d a e
  · rw [if_pos i,if_pos (by omega : t+1≤across d a e)]
    by_cases y : t=walk a e
    · rw [if_pos (by omega : t≤walk a e)]
      by_cases z : t=0
      · cases m <;> simp [long,shift,seek,clock,east,z,←y] <;> omega
      cases m <;> simp [long,shift,seek,clock,east,Nat.pos_of_ne_zero z,←y,z] <;> omega
    rw [if_neg (by omega : ¬t≤walk a e),if_pos (by omega : t≤across d a e)]
    cases m <;> simp [shift,long,east,y] <;> omega
  rw [if_neg i,if_neg (by omega : ¬t+1≤across d a e),
    if_neg (by omega : ¬t≤walk a e)]
  by_cases y : t=across d a e
  · rw [if_pos (by omega : t≤across d a e),y,across]
    cases m <;> simp [shift,long,short] <;> omega
  rw [if_neg (by omega : ¬t≤across d a e)]
  simp [shift,short]
  omega

theorem header (d : Nat) :
    speed d ⟨8,0,24⟩ ∧
    shift ⟨0,0,0⟩ ⟨8,0,24⟩ (budget d 1)=entry true (width d 0) ∧
    ∀ k, 0<k → ¬twice d (shift ⟨0,0,0⟩ ⟨8,0,24⟩ k) := by
  refine ⟨by apply normal <;> decide,?_,?_⟩
  · simp [shift,entry,clock,width,ForwardRhythm.unit]
    omega
  intro k i
  apply quiet
  simp only [safe,away,shift]
  omega

end Rule30.Rotor.Front.Pair.Compass.Duo
