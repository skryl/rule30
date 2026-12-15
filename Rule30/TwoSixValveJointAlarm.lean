import Rule30.TwoSixValveJoint

/-!
A common finite certificate covers all initial flags and all
subsequent choices of the two controls. The time-ten branch
sites are read directly on the unedited orbit.
-/
namespace Rule30.Two.Six.Valve.Rotor.Joint
open Packet (Has evolve)

def put (v : Nat) (i : Nat) (a : Bool) := if v.testBit i=a then v else v ^^^ 2^i

def image (x y a b : Bool) (t : Nat) :=
  if t<10 then evolve (control x y) t
  else evolve (put (put (evolve (control x y) 10) 30 a) 31 b) (t-10)

def Match (v : Nat) (i : Nat) := v.testBit i=true ∧ v.testBit (i+1)=true ∧
  v.testBit (i+2)=false ∧ v.testBit (i+3)=true

instance (v i : Nat) : Decidable (Match v i) := by unfold Match;infer_instance

theorem put_bit (v i j : Nat) (a : Bool) :
    (put v i a).testBit j=if i=j then a else v.testBit j := by
  by_cases e : i=j
  · subst j
    rw [put,if_pos rfl]
    split
    · assumption
    rw [Nat.testBit_xor,Nat.testBit_two_pow_self]
    cases a <;> cases q : v.testBit i <;> simp_all
  rw [put,if_neg e]
  split
  · rfl
  simp [Nat.testBit_two_pow,e]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 10000000 in
private theorem table (x y a b : Bool) (t : Fin 37) :
    Match (image x y a b t.val) (37-t.val) ↔ a=false ∧ b=false ∧ t.val=11 := by
  decide +revert +kernel

variable {u : Row} {x y : Bool} {t : Nat}

theorem Front.packet (h : Front u x y) (a b : Bool) (l : t<37) :
    Has (trial u a b t) (-32+t) (96-2*t) (image x y a b t) := by
  rw [trial,image]
  by_cases p : t<10
  · rw [if_pos p,if_pos p];exact h.region.after t (by omega)
  rw [if_neg p,if_neg p]
  have f : Has (run u 10) (-22) 76 (evolve (control x y) 10) :=
    h.region.after 10 (by decide)
  have g : Has (replace (run u 10) a b) (-22) 76
      (put (put (evolve (control x y) 10) 30 a) 31 b) := by
    intro i k
    rw [put_bit,put_bit,f i k,replace]
    repeat' first | rfl | omega | split
  rw [show -32+(t:Int)= -22+↑(t-10:Nat) by omega]
  exact g.after _ (by omega)

theorem Front.window (h : Front u x y) (a b : Bool) (l : t<37) :
    detector.fires (trial u a b t) ↔ Match (image x y a b t) (37-t) := by
  have r (i : Nat) (k : i≤3) : (image x y a b t).testBit (37-t+i)=trial u a b t (5+i) := by
    rw [h.packet a b l _ (by omega)]
    congr 1;omega
  rw [Match,show (image x y a b t).testBit (37-t)=trial u a b t 5 from r 0 (by decide),
    r 1 (by decide),r 2 (by decide),r 3 (by decide)]
  constructor
  · intro p
    exact ⟨p ⟨0,by decide⟩,p ⟨1,by decide⟩,p ⟨2,by decide⟩,p ⟨3,by decide⟩⟩
  rintro ⟨l₀,l₁,l₂,l₃⟩ ⟨i,k⟩
  change i<4 at k
  have w : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases w with rfl|rfl|rfl|rfl
  · exact l₀
  · exact l₁
  · exact l₂
  exact l₃

theorem Front.edit (h : Front u x y) (a b : Bool) (t : Nat) :
    detector.fires (trial u a b t) ↔ a=false ∧ b=false ∧ t=11 := by
  by_cases l : t<37
  · exact (h.window a b l).trans (table x y a b ⟨t,l⟩)
  exact iff_of_false (h.quiet _ _ (by omega)) (by omega)

theorem Front.controls (h : Front u x y) :
    run u 10 7=true ∧ run u 10 8=(!x) ∧ run u 10 9=y := by
  have f : Has (run u 10) (-22) 76 (evolve (control x y) 10) := h.region.after 10 (by decide)
  have g (x y : Bool) :
      let v := evolve (control x y) 10
      v.testBit 29=true ∧ v.testBit 30=(!x) ∧ v.testBit 31=y := by decide +revert +kernel
  exact ⟨(f 29 (by decide)).symm.trans (g ..).1,(f 30 (by decide)).symm.trans (g ..).2.1,
    (f 31 (by decide)).symm.trans (g ..).2.2⟩

theorem Front.gate (h : Front u x y) (a b : Bool) :
    trial u a b 11 8=(!(a || b)) := by
  change localRule (run u 10 7) a b=_
  rw [h.controls.1,localRule]
  cases a <;> cases b <;> rfl

theorem Front.original (h : Front u x y) (t : Nat) :
    trial u (!x) y t=run u t := by
  have e : replace (run u 10) (!x) y=run u 10 := by
    funext j
    rw [replace]
    split
    · subst j;exact h.controls.2.1.symm
    split
    · subst j;exact h.controls.2.2.symm
    rfl
  rw [trial,e]
  split
  · rfl
  rw [←run_add,Nat.add_sub_of_le (by omega : 10≤t)]

theorem Front.pulse (h : Front u x y) (t : Nat) :
    detector.fires (run u t) ↔ x=true ∧ y=false ∧ t=11 := by
  rw [←h.original t,h.edit]
  simp

end Rule30.Two.Six.Valve.Rotor.Joint
