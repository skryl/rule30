import Rule30.CompassBellCrestGrowth

/-!
An arbitrary number of phases and arbitrary appendants. At every
unmarked phase the length of the corresponding appendant is a
multiple of the number of phases. The marked rule is unrestricted.
The phases of the ones in a complete pass then evolve by a fixed
substitution until the first report.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
open Pulse (Word)
open Plan (Target Slot erase pack)

def Fits (p : Target) := ∀ i, i≠p.mark → (p.prog.rules i).length%p.prog.size=0

variable (p : Target)

def shift (q : p.Phase) (n : Nat) : p.Phase :=
  ⟨(q.val+n)%p.prog.size,Nat.mod_lt _ p.prog.positive⟩

def colours (q : p.Phase) : Word → List p.Phase
  | [] => []
  | b::w => if b then q::colours (p.inc q) w else colours (p.inc q) w

def roots (s : p.Frame) := colours p s.q (erase s.cells)
def children (r i : p.Phase) := colours p r (p.prog.rules i)
def after (s : p.Frame) := (p.advance s).q

theorem still (q : p.Phase) (n : Nat) (e : n%p.prog.size=0) : shift p q n=q := by
  apply Fin.ext
  rw [shift];dsimp
  rw [Nat.add_mod,e,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt q.isLt]

theorem increment (q : p.Phase) (n : Nat) :
    shift p q (n+1)=shift p (p.inc q) n := by
  apply Fin.ext
  rw [shift,shift,Target.inc];dsimp
  rw [Nat.mod_add_mod,show q.val+(n+1)=q.val+1+n by omega]

theorem split (q : p.Phase) (u w : Word) :
    colours p q (u++w)=colours p q u++colours p (shift p q u.length) w := by
  induction u generalizing q with
  | nil => rw [List.length_nil,still p q 0 (Nat.zero_mod _)];rfl
  | cons b u ih =>
    rw [List.cons_append,colours,colours,List.length_cons,increment,ih]
    cases b <;> rfl

theorem positions (q : p.Phase) (u : List Slot) :
    p.sees q u=true ↔ p.mark∈colours p q (erase u) := by
  induction u generalizing q with
  | nil => simp [Target.sees,erase,colours]
  | cons z u ih =>
    cases z with
    | none => exact ih q
    | some b =>
      change ((q==p.mark && b) || p.sees (p.inc q) u)=true ↔
        p.mark ∈ colours p q (b::erase u)
      cases b <;> simp [colours,ih]
      rw [eq_comm (a:=q)]

theorem reports (s : p.Frame) : p.reports s ↔ p.mark∈roots p s :=
  positions p s.q s.cells

theorem scanPhase (q : p.Phase) (u : List Slot) :
    (p.scan q u).q=shift p q (erase u).length := by
  induction u generalizing q with
  | nil => exact (still p q 0 (Nat.zero_mod _)).symm
  | cons z u ih =>
    cases z with
    | none => exact ih q
    | some b => exact (ih _).trans (increment p q _).symm

theorem sourcePhase (s : p.Frame) : after p s=shift p s.q (erase s.cells).length :=
  scanPhase p _ _


private theorem eraseMore (u : Word) (v : List Slot) :
    erase (pack p.width u++v)=u++erase v := by
  rw [erase,List.filterMap_append]
  exact congrArg (fun w => w++erase v) (Plan.erase_pack p.width u)

theorem transformed (a : Fits p) (q r : p.Phase) (u : List Slot)
    (e : p.mark∉colours p q (erase u)) :
    let w := erase (p.scan q u).cells
    colours p r w=(colours p q (erase u)).flatMap (children p r) ∧ w.length%p.prog.size=0 := by
  induction u generalizing q with
  | nil => exact ⟨rfl,Nat.zero_mod _⟩
  | cons z u ih =>
    cases z with
    | none =>
      dsimp only [Target.scan]
      rw [eraseMore,List.nil_append]
      exact ih q e
    | some b =>
      change p.mark∉colours p q (b::erase u) at e
      change let w := erase (pack p.width (p.emit q b)++(p.scan (p.inc q) u).cells)
             colours p r w=(colours p q (b::erase u)).flatMap (children p r) ∧
               w.length%p.prog.size=0
      dsimp only
      rw [eraseMore]
      cases b with
      | false =>
        change _= (colours p (p.inc q) (erase u)).flatMap (children p r) ∧ _
        exact ih (p.inc q) e
      | true =>
        have f : q≠p.mark := fun y => e (List.mem_cons.mpr (.inl y.symm))
        have g := ih (p.inc q) (fun h => e (List.mem_cons.mpr (.inr h)))
        rw [show p.emit q true=p.prog.rules q by rfl,split,still p _ _ (a q f),
          g.1,List.length_append,Nat.add_mod,a q f,g.2]
        exact ⟨rfl,Nat.zero_mod _⟩

theorem advance (a : Fits p) (s : p.Frame) (e : ¬p.reports s) :
    roots p (p.advance s)=(roots p s).flatMap (children p (after p s)) ∧
    after p (p.advance s)=after p s := by
  have g := transformed p a s.q (after p s) s.cells (mt (reports p s).mpr e)
  rw [sourcePhase p (p.advance s)]
  exact ⟨g.1,still p _ _ g.2⟩

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
