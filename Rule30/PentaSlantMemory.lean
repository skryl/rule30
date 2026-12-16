import Rule30.PentaSlantDepth
import Rule30.CompassRingColorUpper

/-! Even with both lengths known in advance, a one-pass summary
needs at least n+1 states between two fields of length n. -/
namespace Rule30.Penta.Slant
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
open Ring.Peak.Color (Count regular)
set_option Elab.async false

def sampleWord (n i : Nat) := List.replicate i true++List.replicate (n-i) false

theorem pick (n i : Nat) (l : i≤n) :
    (sampleWord n i).length=n ∧ (sampleWord n i).count true=i := by
  simp [sampleWord,List.count_append,List.count_replicate];omega

theorem distinguish {S : Type} (n : Nat) (state : Word → S) (accept : S → Word → Prop)
    (h : ∀u v : Word,u.length=n → v.length=n → (accept (state u) v ↔ drains (word u v)))
    (i j : Nat) (l : i≤n) (g : j≤n)
    (e : state (sampleWord n i)=state (sampleWord n j)) : i=j := by
  obtain ⟨a,b⟩ := pick n i l
  obtain ⟨c,d⟩ := pick n j g
  have u := h _ _ a c
  have v := h _ _ c a
  rw [e,(h _ _ c c),padded,padded,b,d] at u
  rw [←e,(h _ _ a a),padded,padded,b,d] at v
  omega

theorem needed {S : Type} (s : Count S) (n : Nat) (state : Word → S) (accept : S → Word → Prop)
    (h : ∀u v : Word,u.length=n → v.length=n → (accept (state u) v ↔ drains (word u v))) :
    n+1≤s.size :=
  Triad.numbers (fun i => s.index (state (sampleWord n i))) _ _
    (fun _ _ => s.below _) (fun i j l g e => distinguish n state accept h i j
      (Nat.le_of_lt_succ l) (Nat.le_of_lt_succ g) (s.distinct _ _ e))

theorem nonregular {L : Word → Prop}
    (h : ∀u v : Word,u.length=v.length → (L (word u v) ↔ drains (word u v))) :
    ¬regular L := by
  rintro ⟨S,⟨s⟩,init,step,flag,r⟩
  let state := fun u : Word => (field false (pad s.size u)).foldl step init
  let accept := fun x v => flag ((field true (pad s.size v)).foldl step x)=true
  suffices s.size+1≤s.size by omega
  apply needed s s.size state accept
  intro u v a b
  rw [←h u v (by omega),←r,word,input,List.foldl_append,a]

theorem language : ¬regular drains :=
  nonregular (fun _ _ _ => Iff.rfl)

end Rule30.Penta.Slant
