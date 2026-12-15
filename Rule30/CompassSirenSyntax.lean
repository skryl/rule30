import Rule30.CompassSirenCode

/-!
The delimiter consists of two adjacent ones. It may be read
without a phase or a word boundary. No ordinary string has that
delimiter, including across concatenations of encoded symbols.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Siren

open Pulse (Word)
open Plan (Target)

def Burst (w : Word) := ∃ u v : Word, w=u++true::true::v

def alarm : Word → Bool
  | [] => false
  | b::w => (b && (w.head? == some true)) || alarm w

theorem nil : ¬Burst [] := by
  rintro ⟨u,v,e⟩
  cases u <;> contradiction

theorem step (b : Bool) (w : Word) :
    Burst (b::w) ↔ (b=true ∧ w.head?=some true) ∨ Burst w := by
  constructor
  · rintro ⟨u,v,e⟩
    cases u with
    | nil =>
      rw [List.nil_append] at e
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact Or.inl ⟨rfl,rfl⟩
    | cons a u => exact Or.inr ⟨u,v,(List.cons.inj e).2⟩
  rintro (⟨rfl,e⟩|⟨u,v,rfl⟩)
  · cases w with
    | nil => contradiction
    | cons a w =>
      obtain rfl := Option.some.inj e
      exact ⟨[],w,rfl⟩
  exact ⟨b::u,v,rfl⟩

theorem test (w : Word) : alarm w=true ↔ Burst w := by
  induction w with
  | nil => simp [alarm,nil]
  | cons b w ih =>
    rw [alarm,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,ih,step]

theorem falseBit (w : Word) : Burst (false::w) ↔ Burst w := by
  simp [step]

theorem beacon (u v : Word) : Burst (u++flag++v) := by
  exact ⟨u++[false],false::v,by simp [flag]⟩

theorem ordinary (b : Bool) (w : Word) :
    Burst (b::false::false::false::w) ↔ Burst w := by
  simp [step]

theorem occurs (u : Tape) : Burst (render u) ↔ none∈u := by
  induction u with
  | nil => simp [render,nil]
  | cons a u ih =>
    cases a with
    | none =>
      rw [render,letter]
      exact iff_of_true (beacon [] _) (by simp)
    | some b =>
      rw [render,letter]
      change Burst (b::false::false::false::render u) ↔ _
      rw [ordinary,ih]
      simp

theorem clear (w : Word) : ¬Burst (encode w) := by
  simp [encode,occurs,plain]

theorem replace (p : Target) (j : Nat) (b : Bool) (w : Word) :
    none∈active p j b ↔ p.marked (Seal.state p j (b::w)) := by
  unfold active
  cases b <;> by_cases h : Bell.phase p j=p.mark <;>
    simp [Plan.Target.marked,Seal.state,plain,h]

theorem safe {p : Target} {j : Nat} {b : Bool} {w : Word}
    (g : ¬p.marked (Seal.state p j (b::w))) :
    active p j b=plain (Bell.emit p j b) := by
  cases b with
  | false => rfl
  | true => rw [active,if_pos rfl,if_neg (fun h : Bell.phase p j=p.mark => g ⟨h,rfl⟩)];rfl

theorem signal {p : Target} {j : Nat} {b : Bool} {w : Word}
    (g : p.marked (Seal.state p j (b::w))) : active p j b=[none] := by
  have e : b=true := Option.some.inj g.2
  rw [active,e,if_pos rfl,if_pos (show Bell.phase p j=p.mark from g.1)]

end Rule30.Rotor.Front.Pair.Compass.Siren
