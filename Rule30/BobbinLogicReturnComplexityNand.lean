import Rule30.BobbinLogicReturnComplexityRows

/-! A complete explicit-row compiler for NAND formulas. A pair holds
both orientations of an action. Swapping the orientations reverses
an entire subformula without repeating the subformula 5^h−1 times. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Rows
open Branch (Same sameValid lever)
open Drift (Sends)
set_option Elab.async false

def base (h i : Nat) (p : Pin) := atom h p (layers lever i [3])
def beacon (h i : Nat) := atom h (.fixed true) (layers lever i (lever 1))
def Pair.thenAnd (p q : Pair) (h i : Nat) := p.bracket (q.bracket (beacon h i))
def Pair.nand (p q : Pair) (h i : Nat) :=
  (p.thenAnd q h i).flip.link (base h (i+1) (.fixed true))

variable {x u v : Tape} {r : Digit} {a : Inputs} {h i : Nat}
  {p q : Pair} {b c : Bool}

theorem carry (f : Signal x u r) (g : Same h u v) (l : x.length+1=h) :
    Signal x v r := by
  intro z
  rw [←g _ (by simp [l])]
  exact f z

theorem base_ok (h i : Nat) (a : Inputs) (p : Pin) :
    Signal (zero i) ((base h i p).fw a) (bit (value a p)) := by
  rw [Pair.fw,base,atom,bank_ok]
  cases value a p
  · intro r
    rw [if_neg (by decide),Action.none,(show ∀r : Digit,r+bit false=r by decide) r]
  exact high [] i

theorem beacon_ok (h i : Nat) (a : Inputs) (r : Digit) :
    Signal (zero i++[r]) ((beacon h i).fw a) (lamp r) := by
  rw [Pair.fw,beacon,atom,bank_ok]
  exact light [] i r

theorem Pair.OK.thenAnd (f : p.OK h a) (g : q.OK h a) (i : Nat) :
    (p.thenAnd q h i).OK h a :=
  f.bracket (g.bracket (atom_ok h a _ _))

theorem Pair.OK.nand (f : p.OK h a) (g : q.OK h a) (i : Nat) :
    (p.nand q h i).OK h a :=
  (f.thenAnd g i).flip.link (atom_ok h a _ _)

theorem nand_ok (f : p.OK h a) (g : q.OK h a) (l : i+2≤h)
    (s : Signal (zero i) (p.fw a) (bit b)) (t : Signal (zero i) (q.fw a) (bit c)) :
    Signal (zero (i+1)) ((p.nand q h i).fw a) (bit (!(b && c))) := by
  have m : (zero i).length+2=i+2 := by simp [zero]
  have n : (zero (i+1)).length+1=i+2 := by simp [zero]
  have rise : zero (i+1)=zero i++[0] := path_next [] i
  have j := sameValid (i+2)
  have d : (beacon h i).OK h a := atom_ok _ _ _ _
  have inner := (g.short l).same (d.short l) (j.refl _) (j.refl _)
  have outer := (f.short l).same ((g.bracket d).short l) (j.refl _) inner
  have w : Signal (zero (i+1)) ((p.thenAnd q h i).fw a) (bit (b && c)) := by
    rw [rise]
    exact carry (gate_ok s t (beacon_ok h i a) m) outer (by simp [zero])
  have a1 := base_ok h (i+1) a (.fixed true)
  rw [Pair.nand,Pair.link_fw]
  exact carry (flip_ok w a1 n) (j.right (((f.thenAnd g i).short l).undo) _) n

inductive Formula where
  | leaf : Pin → Formula
  | nand : Formula → Formula → Formula

def Formula.eval (a : Inputs) : Formula → Bool
  | .leaf p => value a p
  | .nand x y => !(x.eval a && y.eval a)

def Formula.height : Formula → Nat
  | .leaf _ => 0
  | .nand x y => max x.height y.height+1

def Formula.code (h : Nat) : Formula → Nat → Pair
  | .leaf p, i => base h i p
  | .nand x y, i => (x.code h (i-1)).nand (y.code h (i-1)) h (i-1)

theorem Formula.ok (e : Formula) (a : Inputs) (h i : Nat) :
    (e.code h i).OK h a := by
  induction e generalizing i with
  | leaf p => exact atom_ok _ _ _ _
  | nand _ _ ix iy => exact (ix _).nand (iy _) _

theorem Formula.signal (e : Formula) (a : Inputs) (l : e.height≤i) (m : i+1≤h) :
    Signal (zero i) ((e.code h i).fw a) (bit (e.eval a)) := by
  induction e generalizing i with
  | leaf p => exact base_ok h i a p
  | nand x y ix iy =>
    rw [height] at l
    cases i with
    | zero => omega
    | succ i =>
      exact nand_ok (x.ok a h i) (y.ok a h i) m
        (ix (i:=i) (by omega) (by omega)) (iy (i:=i) (by omega) (by omega))

def canvas (e : Formula) (i : Nat) := (e.code (i+1) i).go ++ [(0,.fixed true)]
def layout (e : Formula) (i : Nat) := wire (canvas e i)

theorem output (e : Formula) (a : Inputs) (l : e.height≤i) :
    third (sweepWord ((layout e i).map (value a)) (i+2))=some (e.eval a) := by
  obtain ⟨u,g⟩ := witness (e.signal a l (Nat.le_refl _))
  change third (sweepWord (load (canvas e i) a) (i+2))=_
  rw [sweepWord,stamp,produced,Fifo.exact,install,canvas,codes_add]
  change third (children (turns ⟨0,(e.code (i+1) i).fw a++[0]⟩ (i+1)).ones)=_
  rw [g]
  change third (children (u++[bit (e.eval a)]))=_
  rw [children,List.flatMap_append,List.flatMap_singleton,third,List.reverse_append]
  cases e.eval a <;> rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query.Rows
