import Rule30.DrumMirrorSeal

/-! Certify both controlled point assignments and ordinary Rule 30
execution when the sites already have the designated values. -/
namespace Rule30.DrumMirror.Rail
open Packet Plan.Packed Stride
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Cut := Nat × String × Nat × String

def one (plain : Bool) (n a q : Nat) (b : Option Bool) (c : Cut) : Bool :=
  let z := join 1 19 q a
  let enter := Stride.parse c.2.1
  let out := Stride.parse c.2.2.2
  let m := c.1
  let r := c.2.2.1
  match b with
  | none => (elapsed out == 13) && checkSteps (bump q a none) r (19+n) z out
  | some v =>
    let y := evolve z 8
    (elapsed enter == 8) && checkSteps y m (19+n) z enter &&
    decide (17<m) && (!plain || y.testBit 17 == v) &&
    (elapsed out == 5) && checkSteps (bump q a (some v)) r m (EdgeTrain.edit y 17 v) out

def through (plain : Bool) (m u : Nat) :
    List Nat → List (Option Bool) → List Cut → Nat → Nat → Bool
  | [],[],[],n,a => decide (m≤n) && agree m a u
  | q::qs,b::bs,c::cs,n,a =>
    fits q n a && one plain n a q b c && through plain m u qs bs cs c.2.2.1 (bump q a b)
  | _,_,_,_,_ => false

variable {plain : Bool} {q n a m u : Nat} {x : Row} {qs ys : List Nat}
  {b : Option Bool} {bs : List (Option Bool)} {c : Cut} {cs : List Cut}

theorem one_sound (p : Has x (-19) 19 q) (h : Has x 0 n a) (ok : one plain n a q b c=true) :
    Has (move x b) 0 c.2.2.1 (bump q a b) ∧ (plain=true → Mark x b) := by
  cases b with
  | none =>
    simp only [one,Bool.and_eq_true,beq_iff_eq] at ok
    have g := sound (p.append h) ok.2
    rw [ok.1] at g
    refine ⟨?_,fun _ => trivial⟩
    intro i l
    rw [g i l,move_none,Recurrent.frame]
    congr 1
    omega
  | some v =>
    simp only [one,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    rcases ok with ⟨⟨⟨⟨⟨t,d⟩,enough⟩,val⟩,r⟩,e⟩
    have g := sound (p.append h) d
    rw [t] at g
    have v1 : Has (EdgeTrain.put (run x 8) 6 v) (-11) c.1
        (EdgeTrain.edit (evolve (join 1 19 q a) 8) 17 v) := DrumMirror.replace g 17 v
    have v2 := sound v1 e
    rw [r] at v2
    constructor
    · intro i l
      rw [v2 i l,move,change]
      congr 1
      omega
    intro eq
    simp only [eq,Bool.not_true,Bool.false_or,beq_iff_eq] at val
    exact (g 17 enough).symm.trans val

theorem Held.through (h : Held x (qs++ys) n a) (uQ : qs.all trusted=true)
    (ok : Rail.through plain m u qs bs cs n a=true) :
    Held (Rail.go x bs) ys m u ∧ (plain=true → Source x bs) := by
  induction qs generalizing x bs cs n a with
  | nil =>
    cases bs <;> cases cs <;> try contradiction
    rw [Rail.through,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨⟨h.tape,h.data.replace ok.1 ok.2⟩,fun _ => trivial⟩
  | cons q qs ih =>
    cases bs <;> cases cs <;> try contradiction
    rename_i b bs c cs
    rw [List.all_cons,Bool.and_eq_true] at uQ
    rw [Rail.through,Bool.and_eq_true,Bool.and_eq_true] at ok
    rw [List.cons_append] at h
    obtain ⟨p,t⟩ := h.front uQ.1 ok.1.1
    obtain ⟨v,s⟩ := one_sound p h.data ok.1.2
    obtain ⟨z,d⟩ := ih ⟨t.write b,v⟩ uQ.2 ok.2
    exact ⟨z,fun eq => ⟨s eq,d eq⟩⟩

end Rule30.DrumMirror.Rail
