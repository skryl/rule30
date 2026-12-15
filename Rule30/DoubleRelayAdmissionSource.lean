import Rule30.DoubleRelayAdmission

/-!
One source program for each older-tail length. Its appendants
do not depend on the input bits or the contents of the older tail.
The regenerated older tail consists of zeros of the same length.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission
open Serial (pop)

def old (d : Word) (k : Nat) : Word := if k=0 then d else blanks d.length
def phases (r : Nat) := r+9

def rule (r : Nat) : Nat → Word
  | 0 => aWord
  | 1 => bWord
  | j+2 => if j<r then [] else if j=r then [true] else issue r (j-(r+1))

def tag (r : Nat) : CTS.Program :=
  ⟨phases r,by unfold phases;omega,fun p => rule r p.val⟩

def queue (d : Word) (z : Bits) : Nat → Word
  | 0 => original d z
  | 1 => z.2::((d++[true])++first z)
  | j+2 => if j≤d.length then d.drop j++(true::waiting z)
    else body d.length z (j-(d.length+1))

def here (d : Word) (z : Bits) (k p : Nat) : CTS.Config (tag d.length) :=
  ⟨⟨p%phases d.length,Nat.mod_lt _ (tag d.length).positive⟩,queue (old d k) (spin z k) p⟩

theorem old_length (d : Word) (k : Nat) : (old d k).length=d.length := by
  simp [old,blanks];split <;> simp

theorem delayed (d : Word) (z : Bits) (j : Nat) (u : j≤d.length) :
    queue d z (j+2)=d.drop j++(true::waiting z) := by rw [queue,if_pos u]

theorem bodyAt (d : Word) (z : Bits) (i : Nat) :
    queue d z (d.length+3+i)=body d.length z i := by
  rw [show d.length+3+i=d.length+1+i+2 by omega,queue,if_neg (by omega),
    show d.length+1+i-(d.length+1)=i by omega]

theorem bodyRule (r i : Nat) : rule r (r+3+i)=issue r i := by
  rw [show r+3+i=r+1+i+2 by omega,rule,if_neg (by omega),if_neg (by omega),
    show r+1+i-(r+1)=i by omega]

theorem admissions (d : Word) (z : Bits) :
    pop (rule d.length 0) (queue d z 0)=queue d z 1 ∧
    pop (rule d.length 1) (queue d z 1)=queue d z 2 ∧
    queue d z 2=d++(true::waiting z) := by
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;> simp [original,pair,queue,rule,pop,first,second,waiting,List.append_assoc]

theorem advance (d : Word) (z : Bits) (p : Nat) (l : p<phases d.length) :
    queue d z p≠[] ∧ pop (rule d.length p) (queue d z p)=queue d z (p+1) := by
  match p with
  | 0 => exact ⟨by simp [queue,original,pair],(admissions d z).1⟩
  | 1 => exact ⟨by simp [queue],(admissions d z).2.1⟩
  | j+2 =>
    by_cases u : j<d.length
    · rw [delayed _ _ _ (by omega),delayed _ _ _ (by omega),rule,if_pos u,
        List.drop_eq_getElem_cons u]
      simp only [List.cons_append,pop,List.append_nil,ite_self]
      simp
    by_cases e : j=d.length
    · subst j
      rw [delayed _ _ _ (Nat.le_refl _),List.drop_length,rule,if_neg (by omega),if_pos rfl,
        show d.length+2+1=d.length+3+0 by omega,bodyAt,bodyStart]
      simp [pop,payload]
    have a : j+2=d.length+3+(j-(d.length+1)) := by omega
    rw [a,bodyAt,bodyRule,Nat.add_assoc,bodyAt]
    obtain ⟨v,h⟩ := arm d.length z (j-(d.length+1)) (by unfold phases at l;omega)
    exact ⟨fun t => by rw [t] at h;contradiction,v⟩

theorem initial (d : Word) (z : Bits) :
    here d z 0 0=CTS.initial (tag d.length) (original d z) := by
  simp only [here,Nat.zero_mod,old,if_pos,spin,queue]
  rfl

theorem awake (d : Word) (z : Bits) (k p : Nat) (l : p<phases d.length) :
    ¬CTS.halted (here d z k p) :=
  (advance (old d k) (spin z k) p (by rwa [old_length])).1

theorem ordinary (d : Word) (z : Bits) (k p : Nat) (u : p<phases d.length) :
    CTS.next (here d z k p)=here d z k (p+1) := by
  obtain ⟨ne,e⟩ := advance (old d k) (spin z k) p (by rwa [old_length])
  rw [old_length] at e
  simp only [here,Nat.mod_eq_of_lt u]
  rw [←e,CTS.next]
  cases h : queue (old d k) (spin z k) p with
  | nil => contradiction
  | cons a t => rfl

theorem reset (d : Word) (z : Bits) (k : Nat) :
    here d z k (phases d.length)=here d z (k+1) 0 := by
  have e : queue (old d k) (spin z k) (phases d.length)=
      queue (old d (k+1)) (spin z (k+1)) 0 := by
    rw [show phases d.length=(old d k).length+3+6 by rw [old_length];rfl,
      bodyAt,bodyEnd,continued,old_length,queue,spin]
    simp [old]
  simp only [here,Nat.mod_self,Nat.zero_mod,e]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission
