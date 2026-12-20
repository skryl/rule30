import Rule30.GridRevisitPhaseForkWakeSubtractHoldDistance

/-!
The paired operands occupy disjoint instructions. Each equality
decision is made on a raw site of the same computation as the
downstream moving readout. No comparison result enters the initial
row. The western tail is common at each chosen program length.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Distance
open HiddenFollow.Pair (Bits)
open Ruler (frame)
set_option maxHeartbeats 3500000

def time (a b : Bits) (c : Bool) (n r i : Nat) :=
  Xor.first (4*r)+Xor.elapsed true (code a b c n) i
def ray (i : Nat) := (-1194:Int)-5511*↑i+519

variable (a b : Bits) (c : Bool) (n r : Nat)

theorem west (n : Nat) : ∃u q : Nat,0<q ∧
    ∀(a b f g : Bits) (c d : Bool) (r s : Nat) (i : Int),i<Dense.pivot (point n)-↑u →
    load a b c n r (i-↑q)=load f g d n s i := by
  obtain ⟨u,q,h,e⟩ := Dense.common (point n) (nominal n)
  exact ⟨u,q,h,fun a b f g c d r s i l=>e (core a b c n r) (core f g d n s) (phase n) (phase n) i l⟩

theorem east (i : Int) (l : home 0 (4*r+2)≤i) :
    load a b c n r i=(record false).testBit ((i-3159).toNat%12226) := by
  rw [load,Dense.east _ (by unfold point Half.source;unfold home at l;omega),core]
  apply Xor.right _ _ _ (4*r+1) _ _ l
  intro m h
  simp [Table.Logic.ask,show m≠4*r by omega]

theorem slot (i : Nat) (l : i<jobs n) :
    load a b c n r (Xor.operand i)=code a b c n i := by
  rw [load,Dense.east _ (by unfold point Half.source Xor.operand;omega),core,Xor.pin]

theorem pins (i : Nat) (l : i<n) :
    let x := load a b c n r
    x (Xor.operand (11*i))=a i ∧ x (Xor.operand (11*i+1))=b i ∧
    x (Xor.operand (11*i+9))=(!b i) ∧ x (Xor.operand (11*i+10))=(!a i) ∧
    x (Xor.operand (11*n))=(!c) := by
  have e (q : Nat) (f : q<11) :
      load a b c n r (Xor.operand (11*i+q))=block (a i) (b i) q := by
    rw [slot _ _ _ _ _ _ (by unfold jobs;omega),code,if_neg (by omega),
      show (11*i+q)/11=i by omega,show (11*i+q)%11=q by omega]
  exact ⟨e 0 (by decide),e 1 (by decide),e 9 (by decide),e 10 (by decide),
    by rw [slot _ _ _ _ _ _ (by unfold jobs;omega)];simp [code]⟩

theorem active (i : Nat) (l : i<jobs n) :
    frame (load a b c n r) (time a b c n r i) (ray i)=Xor.value true (code a b c n) i := by
  have s := Xor.begin (Table.Logic.ask r) (code a b c n) (Table.Logic.first r)
  rw [show Table.Logic.ask r (4*r)=true from decide_eq_true rfl] at s
  have h := (s.iterate i).1.raw
  rw [←Ruler.add] at h
  rw [load,Ruler.same (Dense.east (x:=core a b c n r) (j:=point n) (p:=phase n)
    (t:=nominal n)) _ _ (by unfold ray point Half.source;omega)]
  exact h

theorem raw (i : Nat) (l : i<n) :
    let u := 11*i+2
    let t := time a b c n r u
    run (load a b c n r) t (ray u+↑t)=(!(a i ^^ b i)) := by
  rw [←comparison a b c n i l]
  exact active a b c n r _ (by unfold jobs;omega)

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Distance
