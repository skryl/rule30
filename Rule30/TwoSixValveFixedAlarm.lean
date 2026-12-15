import Rule30.TwoSixValveFixed

/-!
The whole pre-pinning interval can be checked on 56 input
cells. Any continuation is allowed on the right.
-/
namespace Rule30.Two.Six.Valve.Rotor.Fixed
open Packet (Has evolve)

def changed (v : Nat) (e : Bool) := if e then v ^^^ 2^26 else v

def image (x y e : Bool) (t : Nat) :=
  if t<6 then evolve (control x y) t
  else evolve (changed (evolve (control x y) 6) e) (t-6)

def Match (v : Nat) (i : Nat) := v.testBit i=true ∧ v.testBit (i+1)=false ∧
  v.testBit (i+2)=true ∧ v.testBit (i+3)=true ∧ v.testBit (i+4)=true

instance (v i : Nat) : Decidable (Match v i) := by unfold Match;infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem table (x y e : Bool) (t : Fin 24) : Match (image x y e t.val) (27-t.val) ↔
    (x ^^ e)=true ∧ y=false ∧ t.val=7 := by
  decide +revert +kernel

variable {u : Row} {x y : Bool} {t : Nat}

theorem Front.packet (h : Front u x y) (e : Bool) (l : t<24) :
    Has (trial u e t) (-24+t) (56-2*t) (image x y e t) := by
  rw [trial,image]
  by_cases p : t<6
  · rw [if_pos p,if_pos p];exact h.region.after t (by omega)
  rw [if_neg p,if_neg p]
  have f : Has (run u 6) (-18) 44 (evolve (control x y) 6) :=
    h.region.after 6 (by decide)
  have g : Has (Edit (run u 6) e) (-18) 44 (changed (evolve (control x y) 6) e) := by
    cases e
    · exact f
    intro i k
    change (evolve _ 6 ^^^ 2^26).testBit i=flip (run u 6) 8 (-18+i)
    rw [Nat.testBit_xor,Nat.testBit_two_pow,f i k,flip]
    by_cases q : i=26
    · subst i;simp
    simp [show 26≠i by omega,show -18+(i:Int)≠8 by omega]
  rw [show -24+(t:Int)= -18+↑(t-6:Nat) by omega]
  exact g.after _ (by omega)

theorem Front.window (h : Front u x y) (e : Bool) (l : t<24) :
    detector.fires (trial u e t) ↔ Match (image x y e t) (27-t) := by
  have r (i : Nat) (k : i≤4) : (image x y e t).testBit (27-t+i)=trial u e t (3+i) := by
    rw [h.packet e l _ (by omega)]
    congr 1;omega
  rw [Match,show (image x y e t).testBit (27-t)=trial u e t 3 from r 0 (by decide),
    r 1 (by decide),r 2 (by decide),r 3 (by decide),r 4 (by decide)]
  constructor
  · intro p
    exact ⟨p ⟨0,by decide⟩,p ⟨1,by decide⟩,p ⟨2,by decide⟩,p ⟨3,by decide⟩,p ⟨4,by decide⟩⟩
  rintro ⟨a,b,c,d,f⟩ ⟨i,k⟩
  change i<5 at k
  have w : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases w with rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  exact f

theorem Front.pulse (h : Front u x y) (e : Bool) (t : Nat) :
    detector.fires (trial u e t) ↔ (x ^^ e)=true ∧ y=false ∧ t=7 := by
  by_cases l : t<24
  · exact (h.window e l).trans (table x y e ⟨t,l⟩)
  exact iff_of_false (h.quiet _ (by omega)) (by omega)

end Rule30.Two.Six.Valve.Rotor.Fixed
