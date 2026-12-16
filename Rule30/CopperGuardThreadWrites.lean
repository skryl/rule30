import Rule30.CopperGuardThreadLive

/-!
At least j+1 ordinary writes precede the protective bit. A further
j+1 generated ordinary records are read and written again before
the delayed choice at test s. Every statement concerns actual
compiled queues.
-/
namespace Rule30.Copper.GuardThread
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age body)

open GuardBatch (zeros rep copies plainJoin)
open Siren (plain packet Tape)

def Printed (s j : Nat) (b : Bool) (i : Nat) :=
  ∃ w, (current s j b (4*i)).tape=true::w ∧
    (current s j b (4*i+1)).tape=w++Siren.encode A

theorem printed (s j i : Nat) (b : Bool) (p : i%4=1) (u : Tape)
    (e : current s j b (4*i)=packet tag i (some true::u)) : Printed s j b i := by
  refine ⟨false::false::false::Siren.render u,?_,?_⟩
  · rw [e];rfl
  rw [shift,e,Siren.opening]
  have f : Bell.phase tag i=⟨1,by decide⟩ := Fin.ext p
  rw [Siren.active,f]
  change false::false::false::Siren.render (u++plain A)=_
  rw [Siren.join];rfl

theorem stem (s j k : Nat) (b : Bool) (h : k≤j) :
    ∃ v, source s j b=rep I k++false::true::v := by
  rcases Nat.eq_or_lt_of_le h with rfl|l
  · exact ⟨(!b)::true::(rep I (s-k)++zeros (pad s k)),by
      simp only [source,D,List.append_assoc,List.cons_append,List.nil_append]⟩
  have e : rep I j=rep I k++(I++rep I (j-k-1)) := by
    rw [←show rep I (j-k-1+1)=I++rep I (j-k-1) from rfl,join,
      show k+(j-k-1+1)=j by omega]
  refine ⟨false::false::(rep I (j-k-1)++D b++rep I (s-j)++zeros (pad s j)),?_⟩
  rw [source,e]
  simp only [I,List.append_assoc,List.cons_append,List.nil_append]

theorem supplied (s j k : Nat) (b : Bool) (h : k≤j) :
    Printed s j b (4*k+1) := by
  obtain ⟨v,e⟩ := stem s j k b h
  have f := fill 0 k rfl (plain (false::true::v))
  rw [copies,show I.length=4 from rfl,Nat.mul_comm k,Nat.zero_add] at f
  apply printed s j _ b (by omega) (plain v++buffer k)
  change Siren.after (Siren.start tag (source s j b)) _=_
  rw [Siren.source,e,plainJoin,Nat.mul_succ,Siren.add _ (4*(4*k)),f]
  change Siren.after (packet tag (4*k) (some false::some true::(plain v++buffer k))) 4=_
  rw [Siren.cycle,show Siren.write tag (4*k) (some false)=[] from rfl,List.append_nil]

theorem rewritten (s j k : Nat) (h : j≤s) (b : Bool) (a : k≤j) :
    Printed s j b (span s j+4*k) := by
  have p := (timing s j h).2.1
  let u := buffer (j-k+1)++opt b++buffer (s-j)
  have g : buffer (j+1)++opt b++buffer (s-j)=buffer k++u := by
    unfold u
    rw [←List.append_assoc,←List.append_assoc,buffers,show k+(j-k+1)=j+1 by omega]
  let v := some false::some false::some false::(buffer (j-k)++opt b++buffer (s-j)++buffer k)
  apply printed s j _ b (by omega) v
  rw [Nat.mul_add,show 4*(4*k)=16*k by omega,shift,initial,g,through _ _ p]
  have f : buffer (j-k+1)=plain A++buffer (j-k) := List.map_append
  unfold u v
  rw [f]
  simp only [List.append_assoc]
  rfl

end Rule30.Copper.GuardThread
