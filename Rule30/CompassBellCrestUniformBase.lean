import Rule30.CompassBellCrestDeckConstruction

/-!
Allow unmarked appendants to change the phase. Only their length
and population residues need to be common across the unmarked
phases. The marked rule remains unrestricted.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform
open Pulse (Word)
open Plan (Target Slot erase)
open Aligned (colours roots after originPhase residue)

structure Pattern (p : Target) where
  stride : Nat
  weight : Nat
  lengths : ∀ q, q≠p.mark → (p.prog.rules q).length%p.prog.size=stride%p.prog.size
  counts : ∀ q, q≠p.mark → (p.prog.rules q).count true%p.prog.size=weight%p.prog.size

structure Key (p : Target) where
  q : p.Phase
  stop : p.Phase
  total : p.Phase
  rank : p.Phase
deriving DecidableEq

variable (p : Target)

def label (r n : p.Phase) : p.Phase → List p.Phase → List (Key p)
  | _, [] => []
  | j, q::u => ⟨q,r,n,j⟩::label r n (p.inc j) u

def records (s : p.Frame) : List (Key p) :=
  let u := roots p s
  label p (after p s) (residue p u.length) (originPhase p) u

def roll (r : p.Phase) (b : Nat) (j : p.Phase) := Aligned.shift p r (b*j.val)
def scale (b : Nat) (j : p.Phase) := roll p (originPhase p) b j

theorem labelLen (r n j : p.Phase) (u : List p.Phase) : (label p r n j u).length=u.length := by
  induction u generalizing j with
  | nil => rfl
  | cons q u ih => rw [label,List.length_cons,ih,List.length_cons]

theorem labels (r n j : p.Phase) (u v : List p.Phase) :
    label p r n j (u++v)=label p r n j u ++ label p r n (Aligned.shift p j u.length) v := by
  induction u generalizing j with
  | nil => rw [List.length_nil,Aligned.still p j 0 (Nat.zero_mod _)];rfl
  | cons q u ih =>
    rw [List.cons_append,label,label,ih,List.length_cons,Aligned.increment]
    rfl

theorem contains (r n j : p.Phase) (u : List p.Phase) :
    (∃ z∈label p r n j u,z.q=p.mark) ↔ p.mark∈u := by
  induction u generalizing j with
  | nil => simp [label]
  | cons q u ih =>
    rw [label,List.mem_cons,←ih (p.inc j)]
    simp only [List.mem_cons]
    constructor
    · rintro ⟨z,e|e,a⟩
      · subst z;exact .inl a.symm
      exact .inr ⟨_,e,a⟩
    rintro (e|⟨z,b,a⟩)
    · exact ⟨_,.inl rfl,e.symm⟩
    exact ⟨_,.inr b,a⟩

theorem reports (s : p.Frame) :
    p.reports s ↔ ∃ z∈records p s,z.q=p.mark := by
  rw [Aligned.reports,records,contains]

theorem population (q : p.Phase) (w : Word) : (colours p q w).length=w.count true := by
  induction w generalizing q with
  | nil => simp [colours]
  | cons b w ih =>
    cases b <;> simp [colours,List.count_cons,ih]

theorem writes (q : p.Phase) (u : List Slot) :
    erase (p.scan q u).cells=(colours p q (erase u)).flatMap p.prog.rules := by
  have e (w : Word) (v : List Slot) :
      erase (Plan.pack p.width w++v)=w++erase v := by
    rw [erase,List.filterMap_append]
    exact congrArg (fun y => y++erase v) (Plan.erase_pack p.width w)
  induction u generalizing q with
  | nil => rfl
  | cons b u ih =>
    cases b with
    | none =>
      simp only [Target.scan,e,List.nil_append]
      exact ih _
    | some b =>
      change erase (Plan.pack p.width (p.emit q b)++(p.scan (p.inc q) u).cells)=
        (colours p q (b::erase u)).flatMap p.prog.rules
      rw [e,ih,colours]
      cases b <;> rfl

theorem written (s : p.Frame) :
    erase (p.advance s).cells=(roots p s).flatMap p.prog.rules := writes p _ _

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Uniform
