import Rule30.LampStopMeterStation

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
set_option Elab.async false
set_option maxHeartbeats 10000000

/-!
A clockless local output on the completed machine. At a single fixed
site, the first of two eight-tick words carries the generated bit.
The integer is reflected in the delay before this event. No assertion
is made about later words after the first event.
-/

namespace Field.Machine.Finite.Beacon

/-- Chronological samples 01001001 for false and 11010100 for true. -/
def codeword (c : Bool) : Nat := if c then 0x2b else 0x92

def Signal (x : Row) (t : Nat) (c : Bool) :=
  ∀ r : Fin 8, Rule30.run x (t+r.val) 0=(codeword c).testBit r.val

def First (x : Row) (t : Nat) (c : Bool) :=
  Signal x t c ∧ ∀ u<t, ∀ d, ¬ Signal x u d

def Waits (x : Row) (t : Nat) := ∀ u<t,Rule30.run x u 0=beat 0 u

variable {x : Row} {s : Nat} {c : Bool}

theorem before (h : Waits x s) (u : Nat) (l : u+7<s) (d : Bool) : ¬Signal x u d := by
  have a : ∀i : Fin 30,∀b : Bool,¬∀r : Fin 8,
      beat 0 (i.val+r.val)=(codeword b).testBit r.val := by decide +kernel
  intro hit
  apply a ⟨u%30,by omega⟩ d
  intro r
  have g := hit r
  rw [h _ (by omega)] at g
  rw [←g,beat,beat]
  exact congrArg (pattern 0).testBit (by dsimp only;omega)

theorem forever (t : Nat) (b : Bool) : ¬Signal wallpaper t b := by
  apply before (s:=t+8) _ t (by omega)
  intro u _
  rw [passive]
  rfl

theorem alarm (a : s%30=12+10*c.toNat)
    (h : ∀t≤s, Rule30.run x t 0=(beat 0 t ^^ decide (t=s))) :
    First x (s-7) c := by
  have p : ∀d : Bool,∀ r : Fin 8,
      (beat 0 (5+10*d.toNat+r.val) ^^ decide (r.val=7))=(codeword d).testBit r.val := by
    decide +kernel
  constructor
  · intro r
    rw [h _ (by omega),←p c r,beat,beat,
      show (s-7+r.val+24*0)%30=(5+10*c.toNat+r.val+24*0)%30 by omega]
    simp [show s-7+r.val=s ↔ r.val=7 by omega]
  · intro u e d
    apply before (s:=s) _ u (by omega)
    intro t ht
    rw [h t (by omega),decide_eq_false (by omega : t≠s),Bool.xor_false]

theorem hear (p : Script) (c : Bool) (l : valid p ⟨c,0⟩) :
    let r := evaluate p ⟨c,0⟩
    First (loaded p c) (stamp p r-7) r.data := by
  dsimp only
  apply alarm _ (response p c l)
  rw [date]
  have : (evaluate p ⟨c,0⟩).data.toNat≤1 := by cases (evaluate p ⟨c,0⟩).data <;> decide
  omega

theorem unique (h : First x s c) (u : Nat) (d : Bool) : First x u d ↔ u=s ∧ d=c := by
  constructor
  · intro g
    have e : u=s := by
      rcases Nat.lt_trichotomy u s with l | e | l
      · exact (h.2 u l d g.1).elim
      · exact e
      · exact (g.2 s l c h.1).elim
    subst u
    refine ⟨rfl,?_⟩
    have r := (g.1 0).symm.trans (h.1 0)
    cases d <;> cases c <;> first | rfl | contradiction
  · rintro ⟨rfl,rfl⟩
    exact h

end Field.Machine.Finite.Beacon
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
