import Rule30.LampStopCarrier29RimAdjustTap

/-! The observed sign comes from a physical site in the 481-ray plate.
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

namespace Adjust.Trigger.Tap
open Rearm (West preload prep Machine)
variable {x : Row} {n t k : Nat} {q : Carry} {s : RingScan.Tape}

theorem mounted (h : West x n=plate s) (i : Nat) (l : i<481) :
    x (-↑(n+i:Nat))=head.testBit i := Rearm.initial h _ l

theorem pressure (l : 2≤n) (a : Shows x n (Return.argument k)) (h : West x n=plate s) :
    Shows x (n+277) (middle k) := by
  let r := 12+2*(Return.argument k).length+2*(middle k).length
  have f := Lane.view x r
  have i := (f.history l (u:=Return.argument k) (by unfold r;omega)).mpr a
  have d := Field.Pair.Prime.parts_ok (n:=r+n) (by omega) ⟨i⟩ (by
    intro j u
    rw [f _ (by omega),show (↑r-↑(r+n+j:Nat):Int)= -↑(n+j:Nat) by omega,
      mounted h _ (by omega),Nat.testBit_mod_two_pow,decide_eq_true u,Bool.true_and]) (read k)
  rw [Nat.add_assoc] at d
  exact (f.history (by omega) (by unfold r;omega)).mp d.future

def Band (x : Row) (n r : Nat) :=
  ∀i : Nat,i<204 → x (-↑(n+i:Nat))=r.testBit i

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

theorem stages (a : Shows x (n+277) (middle k)) (h : West x n=plate s) (l : t≤222) :
    Band (frame x t) (n+277) (traceAt k t) := by
  induction t with
  | zero =>
    rw [Ruler.origin]
    intro i q
    rw [traceAt,Nat.testBit_div_two_pow,show n+277+i=n+(i+277) by omega,mounted h _ (by omega)]
  | succ t ih =>
    rw [Ruler.add,traceAt]
    apply (ih (by omega)).next
    have e : t<(middle k).length := Nat.lt_of_lt_of_le l (valid k)
    rw [List.getElem?_eq_getElem e,Option.getD,Quad.Pulse.Beat.Toggle.trit,Ruler.origin]
    exact a t e


theorem codeRoute (k : Nat) :
    ∃cs,Field.Pair.Prime.parts (Return.argument k) (train++Pair.flag (decide (k<2))) cs 481 head=true := by
  cases k with
  | zero => exact ⟨_,okA⟩
  | succ k =>
    cases k
    · exact ⟨_,okB⟩
    exact ⟨_,okQ⟩

theorem codeIn (r : Nat) (b : Bool) :
    Return.argument (2*r+b.toNat)=signal r b := by
  cases r with
  | zero => cases b <;> rfl
  | succ r =>
    rw [signal,if_neg (by omega),show 2*(r+1)+b.toNat=2*r+b.toNat+2 by omega]
    rfl

theorem sameTest (d : Bool) (k : Nat) : decide (result d k<2)=test d k := by
  rw [←branch,result]
  generalize low d k=b
  cases b <;> simp <;> omega

variable {d : Bool}

theorem loaded (h : Machine x n k (transfer d s)) :
    Shows (frame x 5567) (n+7789) (Return.argument (result d k)) ∧
    West (frame x 5567) (n+7789)=plate s := by
  rw [result,codeIn]
  exact incoming (s:=plate s) h

theorem control (h : Machine x n k (transfer d s)) :
    frame x 5789 (-↑(n+8066:Nat))=test d k := by
  obtain ⟨a,f⟩ := loaded h
  have g := stages (pressure (by omega) a f) f (Nat.le_refl 222) 0 (by decide)
  rw [value,sameTest,←Ruler.add] at g
  exact g

theorem ahead (l : 2≤n) (a : Shows x n (Return.argument k)) (h : West x n=plate s) :
    West (frame x 222) (n+481)=preload (train.drop 222) s := by
  have p : West x (n+481)=preload (train.take 222) (preload (train.drop 222) s) := by
    rw [Rearm.farther h]
    have g (u v : Trace) (w : RingScan.Tape) :
        Repeat.unscan (u++v) w=Repeat.unscan v (Repeat.unscan u w) := by
      induction u generalizing w with
      | nil => rfl
      | cons i u ih => rw [List.cons_append,Repeat.unscan,Repeat.unscan,ih]
    rw [preload,←List.take_append_drop 222 train,List.reverse_append,g]
    simp only [List.take_append_drop]
    rfl
  obtain ⟨cs,c⟩ := codeRoute k
  let r := 12+2*(Return.argument k).length+2*(train++Pair.flag (decide (k<2))).length
  have f := Lane.view x r
  have i := (f.history l (u:=Return.argument k) (by unfold r;omega)).mpr a
  have d := Field.Pair.Prime.parts_ok (n:=r+n) (by omega) ⟨i⟩ (by
    intro j q
    rw [f _ (by omega),show (↑r-↑(r+n+j:Nat):Int)= -↑(n+j:Nat) by omega,mounted h _ q]) c
  rw [Nat.add_assoc] at d
  have g := (f.history (by omega) (by unfold r;omega)).mp d.future
  have z : Shows x (n+481) (train.take 222) := by
    intro j q
    have e : j<train.length := by rw [List.length_take] at q;omega
    have v := g j (by rw [List.length_append];omega)
    rw [List.getElem_append_left e] at v
    rw [List.getElem_take]
    exact v
  have y := Rearm.release (by omega : 2≤n+481) z p
  rw [show (train.take 222).length=222 by decide] at y
  exact y

end Adjust.Trigger.Tap
end Rule30.LampStop.Carrier29.Rim
