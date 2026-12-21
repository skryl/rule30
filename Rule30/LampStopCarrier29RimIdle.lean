import Rule30.LampStopCarrier29Rim

/-! Untouched plates follow their full clock before any arrival. -/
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


variable {x : Row} {n p t : Nat} {o : Plate}

theorem mode_congr {t p : Nat} (h : t%58=p%58) : mode t=mode p := by
  unfold mode
  rw [h]

theorem input_mod (o : Plate) (t : Nat) : o.input (t%58)=o.input t := by
  cases o
  · exact clock_congr (by omega)
  · exact mode_congr (by omega)
  · exact mode_congr (by omega)

theorem Plate.tick_word (o : Plate) (t : Nat) :
    o.word (t+1)=o.tick (o.input t) (o.word t) := by
  unfold Plate.word
  rw [←input_mod o t,←Plate.phase]
  by_cases l : t%58=57
  · rw [l,show (t+1)%58=0 by omega,show Nat.succ 57=58 by rfl,cycle,Plate.phase]
  rw [show (t+1)%58=t%58+1 by omega]

theorem Plate.output_word (o : Plate) (p : Nat) :
    Growth.triple ((o.word p).testBit (o.span-2)) ((o.word p).testBit (o.span-1))=
      mode (p+o.shift) :=
  (tip o ⟨p%58,by omega⟩).trans (mode_congr (by dsimp;omega))

theorem Slot.out (s : Slot x n p o) :
    trit x (n+o.span) 0=mode (p+o.shift) := by
  have : 2≤o.span := by cases o <;> simp [Plate.span]
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,
    show (2-↑(n+o.span:Nat):Int) = -↑(n+(o.span-2):Nat) by omega,
    show (1-↑(n+o.span:Nat):Int) = -↑(n+(o.span-1):Nat) by omega,
    s _ (by omega),s _ (by omega),Plate.output_word]

theorem Slot.next (s : Slot x n p o) (h : trit x n 0=o.input p) :
    Slot (frame x 1) n (p+1) o := by
  intro i hi
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at h
  rw [Three.drift x 0,Ruler.origin,Plate.tick_word,Plate.tick,Nat.testBit_mod_two_pow,
    decide_eq_true hi,Bool.true_and,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,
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
          show -↑(n+1:Nat)+2= (1-↑n:Int) by omega,s 0 (by omega)]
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


theorem Slot.quiet (s : Slot x n p o) (h : ∀r<t,trit x n r=o.input (p+r)) :
    Slot (frame x t) n (p+t) o := by
  induction t with
  | zero => simpa [Ruler.origin]
  | succ t ih =>
    rw [← Nat.add_assoc,Ruler.add]
    apply (ih (fun r l => h _ (by omega))).next
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,←show trit x n t=triple (frame x t (2-↑n))
      (frame x t (1-↑n)) by rfl,h _ (by omega)]

theorem Slot.broadcast (s : Slot x n p o) (h : ∀r<t,trit x n r=o.input (p+r)) :
    ∀r<t,trit x (n+o.span) r=mode (p+o.shift+r) := by
  intro r l
  have f := (s.quiet (t:=r) (fun _ g => h _ (by omega))).out
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,show p+r+o.shift=p+o.shift+r by omega] at f
  exact f

theorem Slot.sync (s : Slot x n p o) (h : ∀r<t,trit x n r=o.input (p+r))
    (f : (p+t)%58=0) : Slot (frame x t) n 0 o := by
  intro j l
  rw [s.quiet h _ l,Plate.word,Plate.word,f]

theorem Slot.route {u v : Trace} (l : 2≤n) (g : Shows x n u) (s : Slot x n 0 o)
    (e : ∃cs,Field.Pair.Prime.parts u v cs o.span o.start=true) :
    Shows x (n+o.span) v := by
  let r := 12+2*u.length+2*v.length
  have f := Lane.view x r
  have i := (f.history l (u:=u) (by unfold r;omega)).mpr g
  obtain ⟨cs,c⟩ := e
  have a := Field.Pair.Prime.parts_ok (n:=r+n) (by omega) ⟨i⟩ (by
    intro j hj
    rw [f _ (by omega),show (↑r-↑(r+n+j:Nat):Int)= -↑(n+j:Nat) by omega,s _ hj]
    rfl) c
  rw [Nat.add_assoc] at a
  exact (f.history (by omega) (by unfold r;omega)).mp a.future

end Rule30.LampStop.Carrier29.Rim
