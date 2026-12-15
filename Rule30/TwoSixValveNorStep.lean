import Rule30.TwoSixValveNorPhase

/-!
An instruction allocates the next two rays. Its addresses contain
only the two source indices. Discovery and phase acquisition run
on the physical trajectory. The logical bit uses a shared reference.
-/
namespace Rule30.Two.Six.Valve.Nor
open Ray.Field (Board Calibrated)
open Track (Line Found)

def Step (s : Board) (r i x y a b : Nat) :=
  ∃ z, Found s (i+2) z ∧ ∃ t, Armed s z i a t ∧ Gate s z i r x y t b

structure Answer (s : Board) (r i x y a b : Nat) : Prop where
  old : ∀ j, j<i → bit s b r j=bit s a r j
  out : bit s b r (i+1)=nor (bit s a r x) (bit s a r y)
  later : a<b
  ready : ∃ z, Found s (i+2) z ∧ z.now+Track.distance z≤b

variable {s : Board} {r i x y a b c : Nat}

theorem step (h : Calibrated s) (l : r<i) (u : x<i) (v : y<i) (a : Nat) :
    ∃ b, Step s r i x y a b := by
  obtain ⟨_,f⟩ := Track.exists_line h (i+2)
  obtain ⟨t,e⟩ := arm h f a
  obtain ⟨_,g⟩ := gate h f (by omega) l u v t
  exact ⟨_,_,f,t,e,g⟩

theorem Step.unique (e : Step s r i x y a b) (d : Step s r i x y a c) : b=c := by
  obtain ⟨_,p,_,q,t⟩ := e
  obtain ⟨_,p',_,q',t'⟩ := d
  rw [←p.unique p'] at q' t'
  rw [←Track.First.unique q q'] at t'
  exact t.unique t'

theorem Step.answer (h : Calibrated s) (l : r<i) (u : x<i) (v : y<i)
    (e : Step s r i x y a b) : Answer s r i x y a b := by
  obtain ⟨z,f,t,p,g⟩ := e
  have c := g.built h f (by omega) l u v
  have k (j : Nat) (e : j<i) : bit s t r j=bit s a r j := by
    rw [bit,bit,p.kept h f l,p.kept h f e]
  have a0 := p.1
  have b0 := c.timing.1
  have := Nat.two_pow_pos i
  exact ⟨fun j e => (c.previous l e).trans (k j e),by rw [c.out,k _ u,k _ v],
    by omega,z,f,by omega⟩

end Rule30.Two.Six.Valve.Nor
