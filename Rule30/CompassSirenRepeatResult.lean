import Rule30.CompassSirenRepeatHold

namespace Rule30.Rotor.Front.Pair.Compass.Siren.Repeat

open Pulse (Word)
open Plan (Target)
open CTS (Program Config initial next)
open Ruler (frame)
open Queue (body launch Panel)
open Retry (scale)

variable {p : Target} {w : Word}

theorem supply (h : Halts next p.marked (initial p.prog w)) (floor width : Nat) :
    ∃ m≥floor, ∃ s≥m, ∃ t, Live p w m s ∧ Blink (board p) (frame (input p w) s) ∧
      At p w (m+4) t ∧ ∀ d<32, ∀ k<width, date p s (3*m) d k<t := by
  let n := floor+width+1
  obtain ⟨m,y,j,u,g⟩ := growth p w h n
  have l : floor+width+1<2^n := Nat.lt_two_pow_self
  let z := 2^n-1
  have e : 2^n=z+1 := by dsimp only [z];omega
  rw [e,more,List.cons_append] at g
  obtain ⟨_,_,⟨s,_,a,_,b,_⟩,_⟩ := Retry.transmit g
  have v : Live p w m s := qualify a b (by rw [g];exact List.cons_ne_nil _ _)
  obtain ⟨t,f,c⟩ := room a g
  obtain ⟨i,r⟩ := sound (ready p w) a
  refine ⟨m,by dsimp [n] at y;omega,s,i,t,v,?_,f,?_⟩
  · rw [board,slot p _ _ r,g]
    refine ⟨?_,rfl⟩
    change (Bell.phase (target p) (4*j)).val%4=0
    rw [scaled];omega
  intro d b k x
  have := capacity z u
  have q : z<2^z := Nat.lt_two_pow_self
  exact c d b k (by omega)

/-- For an arbitrarily late flag and every valid calibration, even
after discarding the first skip samples, every residue is still
available before the next full packet. -/
theorem cover (h : Halts next p.marked (initial p.prog w))
    {L : Nat} (odd : L%2=1) (floor skip : Nat) :
    ∃ m≥floor, ∃ s≥m, ∃ t, Live p w m s ∧ At p w (m+4) t ∧
      ∀ d, Ready (board p) (3*m) d → ∀ r, ∃ i<L,
        let u := date p s (3*m) d (skip+i)
        s+skip≤u ∧ u<t ∧ Low p w m u ∧ u%L=r%L := by
  obtain ⟨m,y,s,a,t,v,g,f,c⟩ := supply h floor (skip+L)
  refine ⟨m,y,s,a,t,v,f,?_⟩
  intro d b r
  obtain ⟨i,l,z⟩ := synchronized odd p s (3*m) d skip r
  have := later p s (3*m) d (skip+i)
  exact ⟨i,l,by omega,c d b.1 _ (by omega),(read v b _).mpr g,z⟩

def Heard (p : Target) (w : Word) (L r floor skip : Nat) :=
  ∃ m≥floor, ∃ s≥m, ∃ t, Live p w m s ∧ At p w (m+4) t ∧
    ∃ d, Ready (board p) (3*m) d ∧ ∃ i<L,
      let u := date p s (3*m) d (skip+i)
      s+skip≤u ∧ u<t ∧ Low p w m u ∧ u%L=r%L

theorem criterion (p : Target) (w : Word) {L : Nat} (odd : L%2=1)
    (r floor skip : Nat) :
    Halts next p.marked (initial p.prog w) ↔ Heard p w L r floor skip := by
  constructor
  · intro h
    obtain ⟨m,y,s,a,t,v,f,c⟩ := cover h odd floor skip
    obtain ⟨d,b⟩ := tune (board p) (3*m)
    exact ⟨m,y,s,a,t,v,f,d,b,c d b r⟩
  rintro ⟨_,_,_,_,_,v,_,_,b,_,_,_,_,g,_⟩
  obtain ⟨i,_,u⟩ := authentic v b g
  exact ⟨i,u⟩

end Rule30.Rotor.Front.Pair.Compass.Siren.Repeat
