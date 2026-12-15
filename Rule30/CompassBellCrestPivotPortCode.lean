import Rule30.CompassBellCrestPivotPortChain

/-!
Input order is initial selector, two final entries, and an arbitrary
sequence of pairs. Each stage contributes exactly 2291 sites to the
finite patch. The installer sees no intermediate selector values.
-/
namespace Rule30.HiddenTile.Difference.Pivot.Port
open Restart (Bits Past install installed)
open Buffer (spanTime)

def first (k : Nat) := origin (margin k) k
def size (k : Nat) := extent (margin k) (duration k)
def date (k : Nat) := contact (margin k) (duration k)
def send (a b s : Bool) (cs : List Card) : Row := fun i =>
  if i<first cs.length then chain a b (margin cs.length) cs i else s

theorem outer (a b s : Bool) (cs : List Card) :
    Past (send a b s cs) (Restart.base (size cs.length)) := by
  intro i hi
  rw [send,if_pos (by unfold first origin port center;unfold Restart.base at hi;omega)]
  exact west _ _ _ _ i hi

def pack : List Card → Bits
  | [] => []
  | c::cs => c.first::c.second::pack cs

def cards : Bits → List Card
  | a::b::v => ⟨a,b⟩::cards v
  | _ => []

theorem unpack (cs : List Card) : cards (pack cs)=cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [pack,cards,ih]

def raw (w : Bits) := cards (w.drop 3)
def board (w : Bits) :=
  send (w[1]?.getD false) (w[2]?.getD false) (w[0]?.getD false) (raw w)

def code := install (fun w => size (raw w).length)
  (fun w => first (raw w).length+1) board

def load (a b s : Bool) (cs : List Card) := code.row (s::a::b::pack cs)

theorem decode (a b s : Bool) (cs : List Card) : raw (s::a::b::pack cs)=cs := unpack cs

theorem initial (a b s : Bool) (cs : List Card) :
    State (load a b s cs) a b (margin cs.length) s cs := by
  have h := installed (size:=fun w => size (raw w).length)
    (endAt:=fun w => first (raw w).length+1) (row:=board) (w:=s::a::b::pack cs)
    (outer _ _ _ _)
  change ∀ i, i<first (raw (s::a::b::pack cs)).length+1 →
    load a b s cs i=send a b s (raw (s::a::b::pack cs)) i at h
  rw [decode] at h
  constructor
  · change load a b s cs (first cs.length)=s
    rw [h _ (by omega),send,if_neg (by omega)]
  change ∀ i<first cs.length,load a b s cs i=_
  intro i hi
  rw [h _ (by omega),send,if_pos hi]

theorem above (a b s : Bool) (cs : List Card) (i : Int) (h : first cs.length<i) :
    load a b s cs i=Station.code.right.read (i-(first cs.length+1)).toNat := by
  have q := Register.abovePatch (fun w => size (raw w).length)
    (fun w => first (raw w).length+1) board (s::a::b::pack cs) i
    (by simp only [decode];omega) (by simp only [decode];unfold first origin port center;omega)
  simp only [decode] at q
  exact q

theorem single (a b : Bool) (cs : List Card) (i : Int) :
    load a b false cs i≠load a b true cs i ↔ i=first cs.length := by
  rcases Int.lt_trichotomy i (first cs.length) with l|q|h
  · rw [(initial a b false cs).2 i l,(initial a b true cs).2 i l]
    simp [show i≠first cs.length by omega]
  · rw [q,first,(initial a b false cs).1,(initial a b true cs).1];simp
  rw [above _ _ _ _ _ h,above _ _ _ _ _ h]
  simp [show i≠first cs.length by omega]

theorem correct (a b s : Bool) (cs : List Card) :
    Outcome (load a b s cs) 0 (answer a b (applyAll s cs))
      (date cs.length+due a b (applyAll s cs) false) :=
  (initial a b s cs).correct (Nat.le_refl _)

theorem eventually (a b s : Bool) (cs : List Card) :
    detector.eventually (load a b s cs) ↔ answer a b (applyAll s cs)=true :=
  outcome (correct _ _ _ _)

theorem bounds (a b s : Bool) (cs : List Card) :
    first cs.length=854+87*↑cs.length ∧ date cs.length=5509+551*cs.length ∧
      (code.data (s::a::b::pack cs)).length=22925+2291*cs.length := by
  simp only [code,install,List.length_ofFn,decode]
  unfold first origin port center date size extent contact duration margin spanTime Restart.base
  omega

end Rule30.HiddenTile.Difference.Pivot.Port
