import Rule30.DoubleRelayFreshSource

/-!
The first six packets expose a,!a,a,b,!b,b. The subsequent
crossings reuse the admission controller. The older sentinel
is followed by an ordinary empty-tail admission round.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh

def frontCode (z : Bits) (i : Nat) :=
  let y := if i<3 then z else swap z
  if i=1 ∨ i=4 then pack (invert true y) else pack y
def frontCommand (i : Nat) := if i=2 ∨ i=5 then exchange else mix true

def resume (d : Word) := 4*d.length+7
def turns (d : Word) := 4*d.length+16
def code (d : Word) (z : Bits) (i : Nat) :=
  if i<6 then frontCode z i else if i<resume d then Admission.code d z (i-4)
  else Admission.code [] z (i-resume d)
def instruction (d : Word) (i : Nat) :=
  if i<6 then frontCommand i else if i+1<resume d then Admission.instruction d (i-4)
  else if i+1=resume d then id else Admission.instruction [] (i-resume d)

theorem prelude (d : Word) (z : Bits) (i : Nat) (u : i<6) :
    instruction d i (code d z i)=code d z (i+1) := by
  rw [instruction,if_pos u,code,if_pos u]
  by_cases e : i=5
  · subst i
    rw [code,if_neg (by decide),if_pos (by unfold resume;omega)]
    change exchange (pack (swap z))=Admission.code d z (entry 0)
    rw [Admission.atEntry _ _ _ (by omega),swapped];rfl
  rw [code,if_pos (by omega)]
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [frontCommand,frontCode,mixed,swapped,restore]

theorem arrival (d : Word) (z : Bits) (i : Nat) :
    code d z (resume d+i)=Admission.code [] z i := by
  rw [code,if_neg (by unfold resume;omega),if_neg (by omega),
    show resume d+i-resume d=i by omega]

theorem crossAt (d : Word) (z : Bits) (j u : Nat) (l : j<d.length) (h : u≤4) :
    code d z (4*j+6+u)=crossing (bit d j) z u := by
  rw [code,if_neg (by omega),if_pos (by unfold resume;omega),
    show 4*j+6+u-4=entry j+u by unfold entry;omega,across _ _ _ _ l h]

theorem ready (d : Word) (z : Bits) : code d z (4*d.length+6)=pack z := by
  rw [code,if_neg (by omega),if_pos (by unfold resume;omega),
    show 4*d.length+6-4=entry d.length by unfold entry;omega,
    atEntry _ _ _ (Nat.le_refl _)]

theorem progress (d : Word) (z : Bits) (i : Nat) (u : i<turns d) :
    instruction d i (code d z i)=code d z (i+1) := by
  by_cases e : i<6
  · exact prelude _ _ _ e
  rw [instruction,if_neg e]
  by_cases l : i+1<resume d
  · rw [if_pos l,code,if_neg e,if_pos (by omega),code,if_neg (by omega),if_pos l,
      Admission.progress _ _ _ (by unfold resume at l;unfold Admission.turns;omega),
      show i+1-4=i-4+1 by omega]
  rw [if_neg l]
  by_cases a : i+1=resume d
  · rw [if_pos a,a,show i=4*d.length+6 by unfold resume at a;omega,ready,
      show resume d=resume d+0 by rfl,arrival]
    rfl
  rw [if_neg a,code,if_neg e,if_neg (by omega),code,if_neg (by omega),if_neg l,
    Admission.progress _ _ _ (by unfold resume;unfold turns at u;change _<9;omega),
    show i+1-resume d=i-resume d+1 by omega]

theorem endAt (d : Word) (z : Bits) : code d z (turns d)=pack (next z) := by
  rw [show turns d=resume d+Admission.turns [].length by rfl,arrival,Admission.endAt]

theorem isZero (d : Word) (z : Bits) (i : Nat) (u : i<turns d) :
    code d z i=0 ↔ ∃ j<6, i=resume d+3+j ∧ z=target j := by
  by_cases l : i<6
  · rw [code,if_pos l]
    refine iff_of_false ?_ (by rintro ⟨j,_,e,_⟩;unfold resume at e;omega)
    simp only [frontCode];split <;> exact nonzero _
  by_cases v : i<resume d
  · rw [code,if_neg l,if_pos v,Admission.isZero _ _ _
      (by unfold resume at v;unfold Admission.turns;omega)]
    unfold begin resume at *
    exact iff_of_false (by rintro ⟨j,_,e,_⟩;omega) (by rintro ⟨j,_,e,_⟩;omega)
  rw [code,if_neg l,if_neg v,Admission.isZero _ _ _
    (by unfold resume;unfold turns at u;change _<9;omega)]
  change (∃ j<6,i-resume d=3+j ∧ z=target j) ↔ _
  exact ⟨fun ⟨j,a,b,c⟩ => ⟨j,a,by omega,c⟩,fun ⟨j,a,b,c⟩ => ⟨j,a,by omega,c⟩⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh
