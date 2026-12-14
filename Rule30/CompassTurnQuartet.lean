import Rule30.CompassTurnStep

/-!
Suppose B(r+4) is the complement of B(r). Among the four changes
B(r) XOR B(r+1) one is exceptional. A window of length one or
three therefore toggles B precisely for r divisible by four.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Turn

def bit (a b c d : Bool) (i : Nat) :=
  let q := match i%4 with
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => d
  q ^^ decide (i%8≥4)

def window (a b c d : Bool) : Nat × Nat :=
  let u := a ^^ b
  let v := b ^^ c
  let w := c ^^ d
  let z := d ^^ !a
  let k := if u=v then (if w=u then (3,z) else (2,w))
          else (if u=w then (1,v) else (0,u))
  if k.2 then (k.1,k.1+1) else (k.1+1,k.1+4)

private theorem table :
    ∀ a b c d : Bool, let h := window a b c d
      h.1<h.2 ∧ h.2≤7 ∧ ∀ r : Fin 4,
        (bit a b c d (r.val+h.1) ^^ bit a b c d (r.val+h.2))=decide (r.val=0) := by
  decide

def offsets (B : Nat → Bool) := window (B 0) (B 1) (B 2) (B 3)

theorem range (B : Nat → Bool) :
    (offsets B).1<(offsets B).2 ∧ (offsets B).2≤7 :=
  ⟨(table _ _ _ _).1,(table _ _ _ _).2.1⟩

theorem phase {B : Nat → Bool} (ant : ∀ k, B (k+4)=(!B k)) (i : Nat) :
    B i=bit (B 0) (B 1) (B 2) (B 3) i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<4
    · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases this with h|h|h|h <;> simp [h,bit]
    have f := ant (i-4)
    rw [Nat.sub_add_cancel (by omega),ih (i-4) (by omega)] at f
    rw [f,bit,bit,show (i-4)%4=i%4 by omega]
    by_cases z : i%8≥4
    · simp [z,show ¬(i-4)%8≥4 by omega]
    simp [z,show (i-4)%8≥4 by omega]

theorem quartet {B : Nat → Bool} (ant : ∀ k, B (k+4)=(!B k)) (i : Nat) :
    (B (i+(offsets B).1) ^^ B (i+(offsets B).2))=decide (i%4=0) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i<4
    · rw [phase ant (i+_),phase ant (i+_),Nat.mod_eq_of_lt h]
      exact (table (B 0) (B 1) (B 2) (B 3)).2.2 ⟨i,h⟩
    have e := ih (i-4) (by omega)
    rw [show (i-4)%4=i%4 by omega] at e
    have g (a : Nat) : B (i+a)=(!B (i-4+a)) := by
      rw [←ant,show i-4+a+4=i+a by omega]
    rw [g,g,←e]
    exact (show ∀ a b : Bool, ((!a) ^^ (!b))=(a ^^ b) by decide) _ _

/-- Choose the polarity once for the device and the address. -/
def oriented (B : Nat → Bool) : Nat × Nat :=
  let w := offsets B
  if B w.1 then (w.1+4,w.2+4) else w

theorem ordered (B : Nat → Bool) :
    (oriented B).1<(oriented B).2 ∧ (oriented B).2≤11 := by
  have h := range B
  simp only [oriented]
  split
  · dsimp;omega
  omega

theorem reference {B : Nat → Bool} (ant : ∀ k, B (k+4)=(!B k)) :
    B (oriented B).1=false := by
  simp only [oriented]
  split
  · rename_i a;rw [ant,a];rfl
  rename_i b;simpa using b

theorem oriented_action {B : Nat → Bool} (ant : ∀ k, B (k+4)=(!B k)) (i : Nat) :
    (B (i+(oriented B).1) ^^ B (i+(oriented B).2))=decide (i%4=0) := by
  simp only [oriented]
  split
  · dsimp only
    rw [←Nat.add_assoc,←Nat.add_assoc,ant,ant,←quartet ant]
    exact (show ∀ a b : Bool, ((!a) ^^ (!b))=(a ^^ b) by decide) _ _
  exact quartet ant i

end Rule30.Rotor.Front.Pair.Compass.Turn
