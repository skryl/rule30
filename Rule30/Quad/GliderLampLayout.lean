import Rule30.Quad.GliderLampBlock

/-! The raw program consists of a fixed header, equal-size independent
instruction blocks and a receiver common to every word of that length. -/
namespace Rule30.Quad.Glider.Lamp.Block
open Branch (Block)

def duration (l : Nat) := 5156+3864*l
def entry (l : Nat) := port (duration l)+↑(6766+5048*l:Nat)
def boundary (l i : Nat) := entry l-3518-5048*↑i
def address (l : Nat) (k : Int) := (-1-(k-(entry l-994))).toNat/2524

theorem width (w : Block) :
    Branch.ticks (program w)=duration w.length ∧ source (program w)=entry w.length := by
  constructor <;> rfl

def prepared (l : Nat) :=
  Branch.arrange (boundary l l) (Branch.baseTime l)
    (Branch.socket (boundary l l-3) (receiver (duration l)))

theorem layout (w : Block) (k : Int) :
    input w k =
      if k<entry w.length then
        if k<boundary w.length w.length then prepared w.length k
        else if k<entry w.length-994 then
          Tally.road (Branch.cards (Tally.program w)) 32 (k-(entry w.length-994))
        else Branch.header.testBit (k-(entry w.length-994)).toNat
      else if k<entry w.length+42 then (Table.mark false).testBit (k-entry w.length).toNat
      else false := by
  rfl

theorem local_bits (w v : Block) (e : w.length=v.length) (k : Int)
    (g : ∀ i,address w.length k=i+1 → Tally.program w (i/2)=Tally.program v (i/2)) :
    input w k=input v k := by
  have equal : Branch.cards (Tally.program w) (address w.length k)=
      Branch.cards (Tally.program v) (address w.length k) := by
    cases h : address w.length k with
    | zero => rfl
    | succ i => rw [Branch.cards,Branch.cards,Tally.deck,Tally.deck,g i h]
  rw [layout,layout,←e,Tally.road,Tally.road]
  unfold address at equal
  rw [equal]

theorem split_high (w p q : Block) (e : p.length=q.length)
    (k : Int) (h : boundary (w.length+p.length) w.length≤k) :
    input (w++p) k=input (w++q) k := by
  apply local_bits _ _ (by simp [e])
  intro i eq
  rw [List.length_append] at eq
  have a : i/2<w.length := by unfold address at eq;unfold boundary at h;omega
  rw [prefixOp _ _ _ a,prefixOp _ _ _ a]

theorem split_low (w p q : Block) (e : p.length=q.length)
    (k : Int) (h : k<boundary (p.length+w.length) p.length) :
    input (p++w) k=input (q++w) k := by
  apply local_bits _ _ (by simp [e])
  intro i eq
  rw [List.length_append] at eq
  have a : p.length≤i/2 := by unfold address at eq;unfold boundary at h;omega
  simp only [suffixOp _ w _ a,suffixOp q w _ (by omega : q.length≤i/2),e]

theorem separation (n a b : Nat) (u : a≤n) (v : b≤n) (k : Int) :
    input (word n a b) k =
      if boundary (2*n) n≤k then input (word n a 0) k else input (word n 0 b) k := by
  obtain ⟨p,q,_⟩ := lengths n a b u v
  obtain ⟨r,s,_⟩ := lengths n 0 0 (by omega) (by omega)
  rw [word,word,word]
  split
  next h => exact split_high _ _ _ (q.trans s.symm) _ (by rw [p,q,show n+n=2*n by omega];exact h)
  next h => exact split_low _ _ _ (p.trans r.symm) _ (by rw [p,q,show n+n=2*n by omega];omega)

end Rule30.Quad.Glider.Lamp.Block
