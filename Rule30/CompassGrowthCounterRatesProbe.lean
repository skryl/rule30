import Rule30.CompassGrowthCounterRatesBeacon

/-!
Two opposite polarities of one periodic discrepancy. The same
physical probe address and the current rows distinguish the final
test from all preceding ones. One Rule 30 step writes the rate bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Beacon
open Queue.Flare
open Center (word_bit)
open Center.Reverse (word short)

def phase (b : Bool) : Nat := if b then 9 else 5
def probe (n d : Nat) := edge n-143*↑d
def out (b : Bool) (j : Int) := if b then j else j+1
def write (z : Row) (b : Bool) (j : Int) := step z (out b j)
def test (z : Row) (b : Bool) (j : Int) := decide (z j=b)

def PinsAt (z : Row) (b : Bool) (j : Int) :=
  if b then z (j-1)=true ∧ z (j+1)=z j else z (j+1)=true

variable {n t : Nat} {z : Row} {b : Bool}

private theorem five (i : Fin 512) (h : (shield 5).testBit i.val=true) :
    i.val.testBit 2=false ∧ i.val.testBit 3=true := by decide +revert +kernel

private theorem nine (i : Fin 512) (h : (shield 9).testBit i.val=true) :
    i.val.testBit 1=true ∧ i.val.testBit 2=true ∧ i.val.testBit 3=true := by decide +revert +kernel

theorem Armed.near (a : Armed z n) (e : t%11=phase b) :
    PinsAt (run z t) b (edge n) ∧ run z t (edge n)=b := by
  have f := a.live.protected a.held t
  rw [e] at f
  have g : edge n-1=Queue.Flare.gate n+↑(1:Nat) := by unfold edge;omega
  have u : edge n+1=Queue.Flare.gate n+↑(3:Nat) := by unfold edge;omega
  cases b with
  | false =>
    have r := five ⟨word (run z t) (Queue.Flare.gate n) 9,short ..⟩ f.2
    dsimp only at r
    rw [word_bit _ _ (by decide),word_bit _ _ (by decide)] at r
    exact ⟨by rw [PinsAt,if_neg (by decide),u];exact r.2,r.1⟩
  | true =>
    have r := nine ⟨word (run z t) (Queue.Flare.gate n) 9,short ..⟩ f.2
    dsimp only at r
    rw [word_bit _ _ (by decide),word_bit _ _ (by decide),word_bit _ _ (by decide)] at r
    rw [PinsAt,if_pos rfl,g,u]
    exact ⟨⟨r.1,r.2.2.trans r.2.1.symm⟩,r.2.1⟩

theorem Armed.far (a : Armed z n) (e : t%11=phase b) {d : Nat} (h : 0<d) :
    PinsAt (run z t) b (probe n d) ∧ run z t (probe n d)=(!b) := by
  have f := a.live.protected a.held t
  rw [e] at f
  have l (v : Int) (g : v≤1) :
      run z t (probe n d+v)=bit (18+39*↑(phase b)+2+v) := by
    rw [f.1 _ (by unfold probe edge;omega)]
    apply same
    unfold probe edge
    omega
  have u := l 0 (by decide)
  rw [Int.add_zero] at u
  cases b
  · exact ⟨(l 1 (by decide)).trans (by decide),u.trans (by decide)⟩
  have k := l (-1) (by decide)
  rw [←Int.sub_eq_add_neg] at k
  rw [PinsAt,if_pos rfl,u,l 1 (by decide),k]
  decide

theorem transfer {j : Int} (h : PinsAt z b j) : write z b j= !(z j) := by
  cases b
  · change localRule (z (j+1-1)) (z (j+1)) (z (j+1+1))=_
    rw [Int.add_sub_cancel,show z (j+1)=true from h]
    cases z j <;> rfl
  change localRule (z (j-1)) (z j) (z (j+1))=_
  rw [PinsAt,if_pos rfl] at h
  rw [h.1,h.2]
  cases z j <;> rfl

theorem Armed.scan (a : Armed z n) (e : t%11=phase b) (d : Nat) :
    let y := run z t
    let j := probe n d
    PinsAt y b j ∧ test y b j=decide (d=0) ∧
      write y b j=if d=0 then !b else b := by
  cases d with
  | zero =>
    obtain ⟨f,r⟩ := a.near e
    simp only [probe,Int.natCast_zero,Int.mul_zero,Int.sub_zero]
    exact ⟨f,by simp [test,r],by rw [transfer f,r];rfl⟩
  | succ d =>
    obtain ⟨f,r⟩ := a.far e (Nat.zero_lt_succ d)
    exact ⟨f,by simp [test,r],by rw [transfer f,r,Bool.not_not];rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Beacon
