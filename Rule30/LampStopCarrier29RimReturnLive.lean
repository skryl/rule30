import Rule30.LampStopCarrier29RimReturnTap

/-! The observed sign comes from a physical site in the 492-ray plate.
The part beyond that site has evolved from independent initial payload. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 2048

namespace Return.Tap
open Rearm (West preload prep Machine)
variable {x : Row} {n t k : Nat} {q : Carry} {s : RingScan.Tape}

theorem mounted (h : West x n=plate s) (i : Nat) (l : i<492) :
    x (-↑(n+i:Nat))=head.testBit i := Rearm.initial h _ l

theorem pressure (l : 2≤n) (a : Shows x n (argument k)) (h : West x n=plate s) :
    Shows x (n+307) (middle k) := by
  let r := 12+2*(argument k).length+2*(middle k).length
  have f := Lane.view x r
  have i := (f.history l (u:=argument k) (by unfold r;omega)).mpr a
  have d := Field.Pair.Prime.parts_ok (n:=r+n) (by omega) ⟨i⟩ (by
    intro j u
    rw [f _ (by omega),show (↑r-↑(r+n+j:Nat):Int)= -↑(n+j:Nat) by omega,
      mounted h _ (by omega),Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and]) (read k)
  rw [Nat.add_assoc] at d
  exact (f.history (by omega) (by unfold r;omega)).mp d.future

def Band (x : Row) (n r : Nat) :=
  ∀i : Nat,i<185 → x (-↑(n+i:Nat))=r.testBit i

theorem Band.next {p : Nat} (s : Band x n p) (h : trit x n 0=q) :
    Band (frame x 1) n (Plate.cell.tick q p) := by
  intro i hi
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at h
  rw [Three.drift x 0,Ruler.origin,Plate.tick,Nat.testBit_mod_two_pow,
    decide_eq_true (by change i<293;omega : i<Plate.cell.span),Bool.true_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,
    Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,s _ hi,←h]
  congr 1
  cases i with
  | zero =>
    rw [show -↑(n+0:Nat)+1=(1-↑n:Int) by omega,show -↑(n+0:Nat)+2=(2-↑n:Int) by omega]
    cases x (1-↑n) <;> cases x (2-↑n) <;> rfl
  | succ i =>
    cases i with
    | zero =>
      rw [show -↑(n+1:Nat)+1= (-↑(n+0:Nat):Int) by omega,
          show -↑(n+1:Nat)+2= (1-↑n:Int) by omega,s 0 (by decide)]
      cases x (1-↑n) <;> cases x (2-↑n) <;>
        simp [Growth.triple, show Nat.testBit 1 1=false by decide, show Nat.testBit 3 1=true by decide]
    | succ i =>
      have z (k : Nat) (l : k≤3) : k.testBit (i+2)=false := by
        apply Nat.testBit_lt_two_pow
        exact Nat.lt_of_lt_of_le (by omega : k<2^2)
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [show -↑(n+(i+2):Nat)+1= (-↑(n+(i+1):Nat):Int) by omega,
        show -↑(n+(i+2):Nat)+2= (-↑(n+i:Nat):Int) by omega,
        s (i+1) (by omega),s i (by omega),
        z _ (by split <;> first | decide | split <;> decide)]
      simp

theorem stages (a : Shows x (n+307) (middle k)) (h : West x n=plate s) (l : t≤239) :
    Band (frame x t) (n+307) (traceAt k t) := by
  induction t with
  | zero =>
    rw [Ruler.origin]
    intro i q
    rw [traceAt,Nat.testBit_div_two_pow,show n+307+i=n+(i+307) by omega,mounted h _ (by omega)]
  | succ t ih =>
    rw [Ruler.add,traceAt]
    apply (ih (by omega)).next
    have e : t<(middle k).length := Nat.lt_of_lt_of_le l (valid k)
    rw [List.getElem?_eq_getElem e,Option.getD,Quad.Pulse.Beat.Toggle.trit,Ruler.origin]
    exact a t e

theorem control (h : Machine x n k (transfer s)) :
    frame x 4125 (-↑(n+5717:Nat))=decide (k≠1) := by
  obtain ⟨a,f⟩ := loaded (s:=plate s) h
  have g := stages (pressure (by omega) a f) f (Nat.le_refl 239) 0 (by decide)
  rw [value,←Ruler.add] at g
  exact g

theorem ahead (l : 2≤n) (a : Shows x n (argument k)) (h : West x n=plate s) :
    West (frame x 239) (n+492)=preload (train.drop 239) s := by
  have p : West x (n+492)=preload (train.take 239) (preload (train.drop 239) s) := by
    rw [Rearm.farther h]
    have g (u v : Trace) (w : RingScan.Tape) :
        Repeat.unscan (u++v) w=Repeat.unscan v (Repeat.unscan u w) := by
      induction u generalizing w with
      | nil => rfl
      | cons i u ih => rw [List.cons_append,Repeat.unscan,Repeat.unscan,ih]
    rw [preload,←List.take_append_drop 239 train,List.reverse_append,g]
    simp only [List.take_append_drop]
    rfl
  obtain ⟨cs,c⟩ := route k
  let r := 12+2*(argument k).length+2*(train++Pair.flag (decide (k≠1))).length
  have f := Lane.view x r
  have i := (f.history l (u:=argument k) (by unfold r;omega)).mpr a
  have d := Field.Pair.Prime.parts_ok (n:=r+n) (by omega) ⟨i⟩ (by
    intro j q
    rw [f _ (by omega),show (↑r-↑(r+n+j:Nat):Int)= -↑(n+j:Nat) by omega,mounted h _ q]) c
  rw [Nat.add_assoc] at d
  have g := (f.history (by omega) (by unfold r;omega)).mp d.future
  have z : Shows x (n+492) (train.take 239) := by
    intro j q
    have e : j<train.length := by rw [List.length_take] at q;omega
    have v := g j (by rw [List.length_append];omega)
    rw [List.getElem_append_left e] at v
    rw [List.getElem_take]
    exact v
  have y := Rearm.release (by omega : 2≤n+492) z p
  rw [show (train.take 239).length=239 by decide] at y
  exact y

end Return.Tap
end Rule30.LampStop.Carrier29.Rim
