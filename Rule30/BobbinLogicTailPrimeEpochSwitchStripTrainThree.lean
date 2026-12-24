import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainImpact

/-! Three independently varied cells. A remote data cell is controlled
by the two receiver operands after an arbitrarily long approach.
The receiver computes its changing operand while the signal travels. -/
namespace Rule30.WriteChain.Strip.Head.Train

def setup (n : Nat) (s e d : Bool) (v : Word) :=
  system true s (true::line (3+n) (pins e d++v))

def impact (n : Nat) := 8*(4+n)

def address (n : Nat) : Int := 9+↑(impact n)

private theorem flight (n : Nat) (s e d : Bool) (v : Word) :
    channel (setup n s e d v) 9 (signal s (line (3+n) (pins e d++v))) := by
  intro j
  rw [setup,system,field,if_neg (by omega),show ((9:Int)+↑j).toNat=j+9 by omega]
  rfl

theorem prepared (n : Nat) (s e d : Bool) (v : Word) :
    ∃w,channel (Rule30.run (setup n s e d v) (8*(3+n)))
      (9+8*↑(3+n:Nat)) (signal s (register e (result e d n)++w)) := by
  obtain ⟨w,h⟩ := held e d v n
  have p := progress (flight n s e d v) (3+n)
  have g := travel s (pins e d++v) (3+n) 0
  rw [Nat.add_zero,line] at g
  rw [g,h] at p
  exact ⟨w,p⟩

theorem fired (n : Nat) (s e d : Bool) (v : Word) :
    meeting (Rule30.run (setup n s e d v) (impact n)) (address n) s e (result e d n) := by
  obtain ⟨w,h⟩ := prepared n s e d v
  have q := progress h 1
  rw [←run_add,path,path,overwrite,show 8*(3+n)+8*1=impact n by unfold impact;omega,
      show (9:Int)+8*↑(3+n:Nat)+8*↑(1:Nat)=address n by unfold address impact;omega] at q
  exact arrive q

theorem three (n : Nat) (s e d : Bool) (v : Word) :
    let x := Rule30.run (setup n s e d v) (impact n+1)
    let b := result e d n
    x (address n+1)=change s e b ∧ x (address n+2)=b := by
  dsimp only
  rw [Rule30.run]
  exact relay (fired n s e d v)

theorem nonlinear (k : Nat) (s e d : Bool) (v : Word) :
    let n := 2*k+1
    let x := Rule30.run (setup n s e d v) (impact n+1)
    x (address n+1)=(s ^^ (e && d)) ∧ x (address n+2)=(d ^^ e) := by
  have a := three (2*k+1) s e d v
  have b : result e d (2*k+1)=(d ^^ e) := by
    rw [parity,show (2*k+1)%2=1 by omega]
    cases d <;> cases e <;> rfl
  have c : change s e (d ^^ e)=(s ^^ (e && d)) := by
    cases s <;> cases e <;> cases d <;> rfl
  dsimp only at a
  rw [b,c] at a
  exact a

end Rule30.WriteChain.Strip.Head.Train
