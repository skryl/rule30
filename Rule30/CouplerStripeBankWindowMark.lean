import Rule30.CouplerStripeBankLinkProgram

/-! A rank installation leaves a permanent first discrepancy on the western rays. This locates the clock origin even if the two rows are installed at different times. -/
namespace Rule30.WriteChain.Bank.Window
open Duplex (Bits)
open Carrier (Agree ray background)
open Strip.Head.Train.Compare.Order
open Strip.Head.Train.Compare.Order.Bridge.Bank (installed displacement target tap)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

structure Mark (x : Row) (t : Nat) : Prop where
  before : Agree 0 x (ray background t)
  first : x 1≠ray background t 1

variable {x y : Row} {n t s : Nat} {w : Nat → Bool} {q : Bool}

theorem marked (h : installed x t n w q) (e : t≤s) : Mark (ray x s) s := by
  have g := Bridge.Bank.follows h (s-t)
  rw [Nat.add_sub_of_le e] at g
  have k : 1<tap n := Bridge.Bank.inside Bridge.Bank.defect _
  have b : ray background (Bridge.Bank.phase t n w+(s-t))=ray background s := by
    rw [Carrier.add,Bridge.Bank.aligned,←Carrier.add,Nat.add_sub_of_le e]
  constructor
  · intro i l
    rw [g _ (by omega),Bridge.Bank.defect.1.after _ _ l,b]
  rw [g _ (by omega)]
  have f := Bridge.Bank.stays Bridge.Bank.defect (Bridge.Bank.phase t n w+(s-t))
  rwa [b] at f

theorem less {c d : Int} (a : Mark (shift x c) s) (b : Mark (shift y d) s)
    (h : Agree (c+1) x y) (l : c<d) : False := by
  have same (j : Int) (e : j≤1) : shift x c j=ray background s (c+j-d) := by
    have g := b.before (c+j-d) (by omega)
    rw [shift,show d+(c+j-d)=c+j by omega] at g
    rw [shift,h _ (by omega),g]
  have f := same (-27) (by decide)
  rw [a.before _ (by decide),Carrier.periodic s (-27) 1 (by decide),
    Carrier.periodic s (c+ -27-d) (c+1-d) (by omega)] at f
  exact a.first ((same 1 (by decide)).trans f.symm)

theorem unique {c d i : Int} (a : Mark (shift x c) s) (b : Mark (shift y d) s)
    (h : Agree i x y) (f : c<i) (g : d<i) : c=d := by
  by_cases l : c<d
  · exact False.elim (less a b (fun j r => h j (by omega)) l)
  by_cases k : d<c
  · exact False.elim (less b a (fun j r => (h j (by omega)).symm) k)
  omega

end Rule30.WriteChain.Bank.Window
