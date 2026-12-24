import Rule30.BobbinLogicDepthCarryRun

/-! The same sixteen preparations realize all input quadruples at every visit, each choice exactly once. The choice of preparation can depend on the visit. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
open Carrier (ray)
open Range (Admits Pulse Inputs)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

def bits (u x y z : Bool) : Nat → Bool
  | 0 => u
  | 1 => x
  | 2 => y
  | _+3 => z

variable {a b : Bool} {p n t d k : Nat} {w r : Row} {u x y z : Bool}

theorem shows :
    Range.Shows w d 4 (fun _ => p*(2*n+1)+t) (bits u x y z) ↔
      Has (epoch w p (2*n+1)) t d u x y z := by
  constructor
  · intro h
    constructor <;> rw [cell,epoch,Bridge.add]
    · exact h 0 (by decide)
    · exact h 1 (by decide)
    · exact h 2 (by decide)
    exact h 3 (by decide)
  intro h i l
  obtain ⟨e,f,g,a⟩ := h
  rw [cell,epoch,Bridge.add] at e f g a
  have b : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases b with b|b|b|b <;> subst i
  · exact e
  · exact f
  · exact g
  exact a

theorem assignments (r : Row) (p n t d : Nat) (u x y z : Bool) :
    ∃w : Row,Range.RangeOf r w d 4 ∧ Has (epoch w p (2*n+1)) t d u x y z ∧
      ∀s : Row,Range.RangeOf r s d 4 → Has (epoch s p (2*n+1)) t d u x y z → s=w := by
  obtain ⟨w,a,g⟩ := Range.all r d 4 (fun _ => p*(2*n+1)+t) (bits u x y z)
  exact ⟨w,a,shows.mp g,fun s l h => Range.unique l a (shows.mpr h) g⟩

theorem inputs (g : Record (program a b) p d) (h : Admits a b d w)
    (e : Has (epoch w p (2*n+1)) (turn a b p d) d u x y z) :
    let s := epoch w p (2*n+1)
    let t := turn a b p d
    recordBit s d=(u ^^ mask a b p d t) ∧ firstAnswer s d=(x ^^ polarity a b p d) := by
  obtain ⟨v,f⟩ := returns g h n
  have m : ∀a b c : Bool,(a ^^ b)=c → a=(c ^^ b) := by decide
  exact ⟨m _ _ _ (v.symm.trans e.enable),m _ _ _ (f.symm.trans e.drive)⟩

theorem programAll (g : Record (program a b) p d) (h : Admits a b d r) (n : Nat)
    (l : 4*k+1<d) (u x y z : Bool) :
    ∃w : Row,Range.RangeOf r w d 4 ∧
      let s := epoch w p (2*n+1)
      let t := turn a b p d
      Run a b p d k s ∧ recordBit s d=(u ^^ mask a b p d t) ∧
        firstAnswer s d=(x ^^ polarity a b p d) ∧ Chain s t d k u x y z := by
  obtain ⟨w,v,f,_⟩ := assignments r p n (turn a b p d) d u x y z
  have m := Range.allowed h v
  have e := inputs g m f
  exact ⟨w,v,execute g m n l,e.1,e.2,repeated k (room g m n l) f⟩

end Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow.Priority.Link.Return.Depth.Use.Carry
