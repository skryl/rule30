import Rule30.HiddenTileHollySpanSource

/-! One fixed six-phase code for the entire generated queue. Validity
and the ordinary cyclic tag update are checked on all phase-code pairs. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle.Span
open Ivy.Fifo (Word takeOne)

abbrev Stage := Fin 6
def phase (k : Nat) : Stage := ⟨k%6,Nat.mod_lt _ (by decide)⟩
def triple (a b c : Bool) : Value := codeValue [!a,b,c]
def logical (i : Value) := i.val ^^^ 4
def op (q : Stage) : Op := fun i =>
  ([224,208,82,74,52,2] : List Nat)[q.val]!.testBit (logical i)
def tape (q : Stage) (i : Value) : Word :=
  ([[[],[true,true],[false,true],[false,true,true,true],[true],[true,true,true],[true,false,true],[true,false,true,true,true]],
    [[],[],[true],[true,true],[true],[false,true],[true,true,true],[false,true,true,true]],
    [[],[false,true],[true],[],[false,true],[true,true,false,true],[true,false,true],[true,true,true]],
    [[],[true],[true,false,true,false],[true],[false],[false,true,false],[true,true,false],[]],
    [[],[],[true,false],[true],[false,true,false,true],[true,false,true],[],[true]],
    [[],[true,false,true],[],[false,true,false,true],[],[false,false,true],[false,true],[]]] :
    List (List Word))[q.val]![logical i]!
def valid (q : Stage) (i : Value) : Bool :=
  ([255,253,247,127,189,107] : List Nat)[q.val]!.testBit (logical i)
def tail (i : Value) : Nat → Value
  | 0 => i
  | k+1 => next (op (phase k)) (tail i k)

theorem raw (a b c : Bool) :
    Hub.first (triple a b c)=a ∧ Hub.second (triple a b c)=b ∧
      Hub.third (triple a b c)=c := by decide +revert +kernel

theorem legal (q : Stage) (i : Value) (h : valid q i=true) :
    valid (phase (q.val+1)) (next (op q) i)=true ∧
    tape (phase (q.val+1)) (next (op q) i)=takeOne (app q.val) (tape q i) ∧
    (tape q i=[] ↔ i=4) := by decide +revert +kernel

theorem reduce (k : Nat) : phase (k+1)=phase ((phase k).val+1) ∧ app k=app (phase k).val := by
  constructor
  · apply Fin.ext;unfold phase;dsimp;omega
  apply congrArg rule.rules
  apply Fin.ext
  change (3+k)%6=(3+k%6)%6
  omega

theorem decoded (a b c : Bool) (ds : Word) (k : Nat) :
    valid (phase k) (tail (triple a b c) k)=true ∧
      tape (phase k) (tail (triple a b c) k)=source a b c ds (drain ds+k) := by
  induction k with
  | zero => rw [Nat.add_zero,released];decide +revert +kernel
  | succ k ih =>
    obtain ⟨l,g,_⟩ := legal _ _ ih.1
    rw [show drain ds+(k+1)=drain ds+k+1 by omega,source.step,drain,offset,(reduce k).2,tail,(reduce k).1]
    exact ⟨l,g.trans (congrArg (takeOne _) ih.2)⟩

theorem empty (a b c : Bool) (ds : Word) (k : Nat) :
    tail (triple a b c) k=4 ↔ source a b c ds (drain ds+k)=[] := by
  obtain ⟨l,h⟩ := decoded a b c ds k
  rw [←h,(legal _ _ l).2.2]

end Rule30.HiddenTile.Holly.Home.Toggle.Span
