import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeUse
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderHighPins

/-! The deep register's high digit at ray 111 can itself enter a
fresh comparison program. The two lower digits are synchronized.
Everything beyond the five literal gate operands may be arbitrary. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Deep
open Carrier (Agree ray)
open High (Exact Block shape count band field entry answer)

def record (x : Row) := valid x [] false ∧ Exact x field

theorem pins (a b c d e : Bool) : record (High.pins a b c d e) :=
  ⟨High.ready _ _ _ _ _,High.window _ _ _ _ _⟩

theorem digit {x : Row} (h : record x) (m : Nat) (l : 4≤m) :
    Exact (Wake.view x m) (shape (count (entry (answer x)) (m-4))) := by
  have a := High.counter (x:=Wake.view x 4) (endless h.1 4) (High.evaluate h.1 h.2) (m-4)
  rw [Wake.plus,show 4+(m-4)=m by omega] at a
  exact a

private theorem table (b : Bool) (n : Nat) :
    High.showsBlock (shape (count (entry b) n)) (band 108 (count 0 n))=true := by
  have a : ∀b : Bool,∀s : Fin 8,
      High.showsBlock (shape (count (entry b) s.val)) (band 108 (count 0 s.val))=true :=
    by decide +kernel
  have e (u : Fin 8) : count u n=count u (n%8) := by
    apply Fin.ext
    change (u.val+n)%8=(u.val+n%8)%8
    omega
  rw [e,e 0]
  exact a b ⟨n%8,by omega⟩

theorem common {x y : Row} (hx : record x) (hy : record y) (m : Nat) (l : 4≤m) :
    Agree 108 (Wake.view x m) (Wake.view y m) := by
  have f := High.shrink (digit hx m l) (table _ _)
  have g := High.shrink (digit hy m l) (table _ _)
  intro j b
  by_cases v : j≤0
  · exact ((endless hx.1 m).1 j v).trans ((endless hy.1 m).1 j v).symm
  have u : (j-1).toNat<(band 108 (count 0 (m-4))).width := by change _<108;omega
  have a := (f _ u).trans (g _ u).symm
  rwa [show ↑(j-1).toNat+1=j by omega] at a

theorem commonRay {x y : Row} (hx : record x) (hy : record y) (t : Nat) (l : 20≤t) :
    Agree (2*↑(t/5)+108) (ray x t) (ray y t) := by
  have f := (common hx hy (t/5) (by omega)).after (t%5)
  intro j b
  have g := f (j-2*↑(t/5)) (by omega)
  rw [Wake.view,Wake.view,translate,translate,←Carrier.add,←Carrier.add,
    show 5*(t/5)+t%5=t by omega,shift,shift,show 2*↑(t/5:Nat)+(j-2*↑(t/5:Nat))=j
      by omega] at g
  exact g

theorem phase {x : Row} (h : record x) (m : Nat) (l : 4≤m) (z : m%8=4) :
    Exact (Wake.view x m) (shape (entry (answer x))) := by
  have e (p : Fin 8) : count p (m-4)=p := by
    apply Fin.ext
    change (p.val+(m-4))%8=p.val
    omega
  have g := digit h m l
  rwa [e] at g

theorem here {x : Row} (h : record x) (m : Nat) (l : 4≤m) (z : m%8=5) :
    pair (shift (Wake.view x m) 110)=(answer x,true) := by
  have e (p : Fin 8) : count p (m-4)=p+1 := by
    apply Fin.ext
    change (p.val+(m-4))%8=(p.val+1)%8
    omega
  have g := digit h m l
  rw [e] at g
  have f (b : Bool) :
      let r := shape (entry b+1)
      111<r.width ∧ (r.word.testBit 110,r.word.testBit 111)=(b,true) :=
    by decide +revert +kernel
  obtain ⟨a,b⟩ := f (answer x)
  rw [←b]
  exact Prod.ext (g 110 (by omega)) (g 111 a)

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Deep
