import Rule30.LampStopCarrier29RimQuarter

/-! The next register returns to its initial word after 116 ticks. A single
58-tick waiting period swaps its two phases, without changing its input drive. -/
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



namespace Adjust.Quarter

def shift (d : Bool) := 69+58*d.toNat
def tick (q : Carry) (u : Nat) :=
  (u ^^^ (u<<<1 ||| u<<<2 ||| (if q=hot then 3 else if q=warm then 1 else 0)))%2^498
def turn : Nat → Nat
  | 0 => root
  | t+1 => tick (mode t) (turn t)
def word (p : Nat) := turn (p%116)
def Band (x : Row) (n p : Nat) := ∀i : Nat,i<498 → x (-↑(n+i:Nat))=(word p).testBit i

theorem two : turn 58=other ∧ turn 116=root := by decide +kernel

theorem crest : ∀j : Fin 116,
    Growth.triple ((turn j.val).testBit 496) ((turn j.val).testBit 497)=beat j.val := by
  decide +kernel

theorem phase (d : Bool) : turn (58*d.toNat)=phaseBit d := by
  cases d
  · rfl
  exact two.1

theorem tick_word (p : Nat) : word (p+1)=tick (mode p) (word p) := by
  unfold word
  rw [mode_congr (show p%58=p%116%58 by omega),←turn]
  by_cases h : p%116=115
  · rw [h,show (p+1)%116=0 by omega,show Nat.succ 115=116 by rfl,two.2,turn]
  rw [show (p+1)%116=p%116+1 by omega]

theorem beat_congr {t p : Nat} (h : t%116=p%116) : beat t=beat p := by
  unfold beat
  rw [h]

variable {x : Row} {n t p : Nat}

theorem Band.sound (s : Band x n p) : trit x (n+498) 0=beat p := by
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,
    show (2-↑(n+498:Nat):Int) = -↑(n+496:Nat) by omega,
    show (1-↑(n+498:Nat):Int) = -↑(n+497:Nat) by omega,
    s _ (by omega),s _ (by omega)]
  exact (crest ⟨p%116,by omega⟩).trans (beat_congr (by dsimp;omega))

theorem Band.next (s : Band x n p) (h : trit x n 0=mode p) :
    Band (frame x 1) n (p+1) := by
  intro i hi
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at h
  rw [Three.drift x 0,Ruler.origin,tick_word,tick,Nat.testBit_mod_two_pow,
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


theorem Band.quiet (s : Band x n p) (h : ∀r<t,trit x n r=mode (p+r)) :
    Band (frame x t) n (p+t) := by
  induction t with
  | zero => simpa [Ruler.origin]
  | succ t ih =>
    rw [← Nat.add_assoc,Ruler.add]
    apply (ih (fun r l => h _ (by omega))).next
    rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,←show trit x n t=triple (frame x t (2-↑n))
      (frame x t (1-↑n)) by rfl,h _ (by omega)]


theorem Band.steady (s : Band x n p) (h : ∀r<t,trit x n r=mode (p+r)) :
    ∀r<t,trit x (n+498) r=beat (p+r) := by
  intro r l
  have f := (s.quiet (t:=r) (fun _ g => h _ (by omega))).sound
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin] at f
  exact f

theorem Band.enter {d : Bool} {u v : Trace} (l : 2≤n) (g : Shows x n u)
    (s : Band x n p) (z : p%116=58*d.toNat)
    (e : ∃cs,Field.Pair.Prime.parts u v cs 498 (phaseBit d)=true) :
    Shows x (n+498) v := by
  let r := 12+2*u.length+2*v.length
  have f := Lane.view x r
  have i := (f.history l (u:=u) (by unfold r;omega)).mpr g
  obtain ⟨cs,c⟩ := e
  have a := Field.Pair.Prime.parts_ok (n:=r+n) (by omega) ⟨i⟩ (by
    intro j hj
    rw [f _ (by omega),show (↑r-↑(r+n+j:Nat):Int)= -↑(n+j:Nat) by omega,s _ hj,word,z,phase]) c
  rw [Nat.add_assoc] at a
  exact (f.history (by omega) (by unfold r;omega)).mp a.future

end Adjust.Quarter
end Rule30.LampStop.Carrier29.Rim
