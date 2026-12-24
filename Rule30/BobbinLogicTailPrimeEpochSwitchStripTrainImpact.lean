import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainWire

/-! An incoming bit writes a remote register. Its previous data bit,
which may already have been flipped repeatedly, controls a second write.
The two results lie next to each other in one ordinary physical row. -/
namespace Rule30.WriteChain.Strip.Head.Train

def meeting (x : Row) (i : Int) (s e d : Bool) :=
  x i=(s ^^ e) ∧ x (i+1)=false ∧ x (i+2)=(e && d) ∧ x (i+3)=(!e && d)

def change (s e d : Bool) := s ^^ (e && !d)

theorem relay {x : Row} {i : Int} {s e d : Bool} (h : meeting x i s e d) :
    Rule30.step x (i+1)=change s e d ∧ Rule30.step x (i+2)=d := by
  obtain ⟨a,b,c,f⟩ := h
  rw [Rule30.step,Rule30.step,show i+1-1=i by omega,show i+2-1=i+1 by omega,
    show i+1+1=i+2 by omega,show i+2+1=i+3 by omega,a,b,c,f]
  cases e <;> cases s <;> cases d <;> decide

theorem arrive {x : Row} {i : Int} {s e d : Bool} {v : Word}
    (h : channel x i ((s ^^ e)::false::tail e d v)) :
    meeting x i s e d := by
  obtain ⟨a,b⟩ := (puts e d v).2
  generalize tail e d v=w at h a b
  have l := h 0
  rw [Int.natCast_zero,Int.add_zero] at l
  exact ⟨l,h 1,(h 2).trans a,(h 3).trans b⟩

theorem cross (n : Nat) (a s e d : Bool) (v : Word) :
    meeting (Rule30.run (wire n a s e d v) (8*(n+1))) (9+8*↑(n+1:Nat))
      s e (result e d n) := by
  have g := arrivalWire n a s e d v
  rw [store] at g
  exact arrive g

theorem exchange (n : Nat) (a s e d : Bool) (v : Word) :
    let x := Rule30.run (wire n a s e d v) (8*(n+1)+1)
    let j : Int := 9+8*↑(n+1:Nat)
    let b := result e d n
    x (j+1)=change s e b ∧ x (j+2)=b := by
  dsimp only
  rw [Rule30.run]
  exact relay (cross n a s e d v)

end Rule30.WriteChain.Strip.Head.Train
