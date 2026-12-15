import Rule30.DoubleRelayFresh

/-!
The waiting list after both appends is D 1 a b. The old digits
pass under empty rules. The sentinel then writes a fresh 1 behind
a and b, giving the admission machine its two new inputs.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh
open Serial (pop)

def phases (m : Word) := m.length+14
def rule (m : Word) (p : Nat) :=
  if p<4 then gateRule p else
  if p<m.length+4 then [] else
  if p=m.length+4 then [true] else
  if p<m.length+8 then Admission.rule 0 (p-(m.length+5)) else issue m (p-(m.length+8))

def tag (m : Word) : CTS.Program :=
  ⟨phases m,by unfold phases;omega,fun i => rule m i.val⟩

def queue (d m : Word) (z : Bits) (p : Nat) :=
  if p<4 then header d z p else
  if p≤m.length+4 then d.drop (p-4)++[true,z.1,z.2] else
  if p<m.length+8 then Admission.queue [] z (p-(m.length+5)) else body m z (p-(m.length+8))

def here (s : Supply) (z : Bits) (k p : Nat) : CTS.Config (tag s.later) :=
  ⟨⟨p%phases s.later,Nat.mod_lt _ (tag s.later).positive⟩,
    queue (old s k) s.later (spin z k) p⟩

theorem young (d m : Word) (z : Bits) (p : Nat) (l : p≤4) :
    queue d m z p=header d z p := by
  by_cases e : p<4
  · rw [queue,if_pos e]
  rw [show p=4 by omega,queue,if_neg (by decide),if_pos (by omega)]
  rfl

theorem delayed (d m : Word) (z : Bits) (j : Nat) (l : j≤m.length) :
    queue d m z (j+4)=d.drop j++[true,z.1,z.2] := by
  rw [queue,if_neg (by omega),if_pos (by omega),show j+4-4=j by omega]

theorem entrance (d m : Word) (z : Bits) (i : Nat) (l : i<3) :
    queue d m z (m.length+5+i)=Admission.queue [] z i ∧
      rule m (m.length+5+i)=Admission.rule 0 i := by
  rw [queue,if_neg (by omega),if_neg (by omega),if_pos (by omega),rule,if_neg (by omega),
    if_neg (by omega),if_neg (by omega),if_pos (by omega),
    show m.length+5+i-(m.length+5)=i by omega]
  exact ⟨rfl,rfl⟩

theorem transfer (d m : Word) (z : Bits) (i : Nat) :
    queue d m z (m.length+8+i)=body m z i ∧ rule m (m.length+8+i)=issue m i := by
  rw [queue,if_neg (by omega),if_neg (by omega),if_neg (by omega),rule,
    if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    show m.length+8+i-(m.length+8)=i by omega]
  exact ⟨rfl,rfl⟩

theorem advance (d m : Word) (z : Bits) (e : d.length=m.length) (p : Nat) (u : p<phases m) :
    queue d m z p≠[] ∧ pop (rule m p) (queue d m z p)=queue d m z (p+1) := by
  by_cases a : p<4
  · rw [young _ _ _ _ (by omega),young _ _ _ _ (by omega),rule,if_pos a]
    obtain ⟨v,h⟩ := front d z p a
    exact ⟨fun t => by rw [t] at h;contradiction,v⟩
  by_cases l : p<m.length+4
  · let j := p-4
    have v : j<d.length := by unfold j;omega
    rw [show p=j+4 by unfold j;omega,delayed _ _ _ _ (by omega),
      show j+4+1=j+1+4 by omega,delayed _ _ _ _ (by omega),rule,if_neg (by omega),
      if_pos (by omega),List.drop_eq_getElem_cons v]
    simp only [List.cons_append,pop,List.append_nil,ite_self]
    simp
  by_cases h : p=m.length+4
  · subst p
    rw [delayed _ _ _ _ (by omega),List.drop_eq_nil_of_le (by omega),rule,if_neg (by omega),
      if_neg (by omega),if_pos rfl,show m.length+4+1=m.length+5+0 by omega,
      (entrance _ _ _ _ (by decide)).1]
    exact ⟨by simp,rfl⟩
  by_cases g : p<m.length+8
  · let i := p-(m.length+5)
    have a : i<3 := by unfold i;omega
    obtain ⟨v,b⟩ := entrance d m z i a
    rw [show p=m.length+5+i by unfold i;omega,v,b]
    obtain ⟨ne,up⟩ := Admission.advance [] z i (by change i<9;omega)
    rw [List.length_nil] at up
    rw [up,Nat.add_assoc]
    refine ⟨ne,?_⟩
    by_cases t : i+1<3
    · exact (entrance d m z _ t).1.symm
    rw [show i+1=3 by omega,show m.length+5+3=m.length+8+0 by omega,
      (transfer _ _ _ _).1,bodyStart]
    exact (Admission.bodyAt [] z 0).trans (Admission.bodyStart 0 z)
  let i := p-(m.length+8)
  have a : i<6 := by unfold i;unfold phases at u;omega
  obtain ⟨v,b⟩ := transfer d m z i
  rw [show p=m.length+8+i by unfold i;omega,v,b,Nat.add_assoc,(transfer _ _ _ _).1]
  obtain ⟨e,h⟩ := arm m z i a
  exact ⟨fun t => by rw [t] at h;contradiction,e⟩

theorem initial (s : Supply) (z : Bits) :
    here s z 0 0=CTS.initial (tag s.later) (start s.initial z) := by
  simp only [here,Nat.zero_mod,old,if_pos,spin];rfl

theorem ordinary (s : Supply) (z : Bits) (k p : Nat) (u : p<phases s.later) :
    CTS.next (here s z k p)=here s z k (p+1) := by
  obtain ⟨v,e⟩ := advance (old s k) s.later (spin z k) (old_length _ _) p u
  simp only [here,Nat.mod_eq_of_lt u]
  rw [←e,CTS.next]
  cases a : queue (old s k) s.later (spin z k) p with
  | nil => contradiction
  | cons h t => rfl

theorem reset (s : Supply) (z : Bits) (k : Nat) :
    here s z k (phases s.later)=here s z (k+1) 0 := by
  have e : queue (old s k) s.later (spin z k) (phases s.later)=
      queue (old s (k+1)) s.later (spin z (k+1)) 0 := by
    rw [show phases s.later=s.later.length+8+6 by rfl,
      (transfer _ _ _ _).1,bodyEnd,again,young _ _ _ _ (by decide),header,spin]
    simp [old]
  simp only [here,Nat.mod_self,Nat.zero_mod,e]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh
