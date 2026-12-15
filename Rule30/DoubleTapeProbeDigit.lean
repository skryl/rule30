import Rule30.DoubleTapeProbeWheel

/-! A genuine early write of the two-bit phase. At the zero
opening both bits are held. At a positive opening the two new bits
are read after 16 ticks and recur on the very next decrement. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel
open Ruler Receiver.Wave.Dispatch
open Rule30.Plan.Packed (pack pack_bit pack_lt ones ones_bit)
set_option Elab.async false

def Ready (x : Row) (d : Digit) (n : Nat) :=
  Stored x false n ∧ Fits x (-8) 6 (word d)
def load (d : Digit) (n : Nat) :=
  row (fun j => if j< -8 then false else (word d).testBit (j+8).toNat) false n
def turn (d : Digit) (zero : Bool) := if zero then d else pred d
def value (x : Row) := (x (-7)).toNat+2*(x (-8)).toNat
def sub (d : Digit) (i : Nat) : Digit := ⟨(d.val+3*i)%4,by omega⟩

variable {x : Row} {d : Digit} {i n : Nat}

theorem load.ready (d : Digit) (n : Nat) : Ready (load d n) d n := by
  refine ⟨row.stored ..,?_⟩
  intro j hi
  rw [load,row,if_pos (by omega),if_neg (by omega),show ((-8:Int)+↑j+8).toNat=j by omega]

theorem read {d : Digit} (h : Fits x (-8) 2 (word d)) : value x=d.val := by
  rw [value,show x (-7)=_ from h 1 (by decide),show x (-8)=_ from h 0 (by decide)]
  exact (show ∀ a : Digit, ((word a).testBit 1).toNat+2*((word a).testBit 0).toNat=a.val
    by decide +kernel) d

theorem Ready.read (h : Ready x d n) : value x=d.val :=
  Wheel.read (fun _ hi => h.2 _ (by omega))

theorem Ready.phase (h : Ready x d n) : Phase (clearEast x) 8 (raw (initial d)) := by
  constructor
  · have a : Fits x (-2) 2 3 := by
      intro i hi
      have g : Fits x (-2) 12 3415 := h.1.probe.1.now
      exact (g i (by omega)).trans
        ((show ∀ j : Fin 2, (3415:Nat).testBit j.val=(3:Nat).testBit j.val by decide) ⟨i,hi⟩)
    have f := h.2.join a ((show ∀ j : Digit, word j<2^6 by decide) d)
    intro j hi
    rw [clearEast,if_pos (by omega)]
    rw [show raw (initial d)=word d ||| (3 <<< 6) from
      (show ∀ k : Digit, raw (initial k)=word k ||| (3 <<< 6) by decide +kernel) d]
    exact f j hi
  intro j lo
  rw [clearEast,seed]
  split
  · have r := h.1.1 (j+2).toNat (by omega)
    rwa [show (-2:Int)+↑(j+2).toNat=j by omega] at r
  rfl

theorem Ready.tick (h : Ready x d (n+1)) :
    Ready (frame x 64640) (pred d) n := by
  have a := h.phase.travel 20
  have b (j : Digit) : LowEq (raw (orbit (initial j) 20)) (word (pred j)) 6 :=
    (show ∀ k : Digit, LowEq (raw (orbit (initial k) 20)) (word (pred k)) 6 by decide +kernel) j
  refine ⟨h.1.tick,?_⟩
  intro j hj
  rw [h.1.west (m:=1) (by omega) _ (by decide) _ (by omega)]
  exact (a.1 j (by omega)).trans ((b d).read j hj)

theorem Ready.advance (h : Ready x d n) (le : i≤n) :
    Ready (frame x (duration i)) (sub d i) (n-i) := by
  induction i with
  | zero =>
    rw [show duration 0=0 by rfl,Ruler.origin,show sub d 0=d by apply Fin.ext;simp [sub];omega]
    exact h
  | succ i ih =>
    have t := ih (by omega)
    rw [show n-i=n-(i+1)+1 by omega] at t
    rw [show duration (i+1)=duration i+64640 by unfold duration;omega,Ruler.add,
      show sub d (i+1)=pred (sub d i) by
        apply Fin.ext
        change (d.val+3*(i+1))%4=((d.val+3*i)%4+3)%4
        omega]
    exact t.tick

def nine (a w : Nat) := (evolve (a ||| (3415 <<< w)) 9 &&& ones w) ||| (8 <<< w)
def fixed (a w : Nat) := evolve (nine a w) 2 &&& ones (w+2)
def panel (a w : Nat) (b : Bool) := fixed a w ||| (b.toNat <<< (w+2))

private theorem ones_lt (w : Nat) : ones w<2^w := by
  rw [ones,Nat.shiftLeft_eq,Nat.one_mul]
  have : 0<2^w := Nat.pow_pos (by decide)
  omega

theorem probe {a w : Nat} (l : Fits x (-2-w) w a) (h : Mode x 1)
    (lt : a<2^w)
    (e : w≤Quick.clear (a ||| (3415 <<< w)) (w+12) 9)
    (g : w+2≤Quick.clear (nine a w) (w+4) 2) :
    Fits (frame x 11) (-2-w) (w+2+1) (panel a w (sample x)) := by
  have p : Fits x (-2-↑w+↑w) 12 3415 := by rw [Int.sub_add_cancel];exact h.now
  have f : Fits (frame x 9) (-2-↑w) w (evolve (a ||| (3415 <<< w)) 9 &&& ones w) := by
    intro j hj
    rw [Nat.testBit_and,ones_bit,decide_eq_true hj,Bool.and_true]
    exact Quick.reveal (l.join p lt) 9 j (Nat.lt_of_lt_of_le hj e)
  have u : Fits (frame x 9) (-2-↑w+↑w) 4 8 := by rw [Int.sub_add_cancel];exact h.later
  have b : Fits (frame x 9) (-2-↑w) (w+4) (nine a w) :=
    f.join u (Nat.lt_of_le_of_lt Nat.and_le_right (ones_lt w))
  have r : Fits (frame x 11) (-2-↑w) (w+2) (fixed a w) := by
    intro j hj
    rw [fixed,Nat.testBit_and,ones_bit,decide_eq_true hj,Bool.and_true,
      show 11=9+2 by decide,Ruler.add]
    exact Quick.reveal b 2 j (Nat.lt_of_lt_of_le hj g)
  have s : Fits (frame x 11) (-2-↑w+↑(w+2:Nat)) 1 (sample x).toNat := by
    intro j hj
    rw [show (-2:Int)-↑w+↑(w+2:Nat)+↑j=0 by omega,show j=0 by omega]
    change sample x=_
    cases sample x <;> decide
  exact r.join s (Nat.lt_of_le_of_lt Nat.and_le_right (ones_lt _))

theorem Ready.panel (h : Ready x d n) :
    Fits (frame x 11) (-8) 9 (Wheel.panel (word d) 6 (decide (n=0))) := by
  have ok (k : Digit) : word k<2^6 ∧
      6≤Quick.clear (word k ||| (3415 <<< 6)) 18 9 ∧
      8≤Quick.clear (nine (word k) 6) 10 2 := by decide +revert +kernel
  obtain ⟨a,b,c⟩ := ok d
  have r := Wheel.probe (w:=6) h.2 h.1.probe.1 a b c
  rw [h.1.probe.2,Bool.false_xor] at r
  exact r

theorem gate {b : Bool} (f : Fits x (-8) 9 (panel (word d) 6 b)) :
    Fits (frame x 5) (-8) 2 (word (turn d b)) := by
  let u := pack (fun j => x (1+j)) 3
  have g : Fits x 1 3 u := by
    intro j hj
    unfold u
    rw [pack_bit,decide_eq_true hj,Bool.true_and]
  have p := f.join g ((show ∀ k : Digit, ∀ e, panel (word k) 6 e<2^9 by decide +kernel) _ _)
  have r (k : Digit) (e : Bool) (v : Fin 8) :
      LowEq (evolve (panel (word k) 6 e ||| (v.val <<< 9)) 5) (word (turn k e)) 2 :=
    by decide +revert +kernel
  intro i hi
  exact (Receiver.Wave.Dispatch.read p 5 i (by omega)).trans
    ((r d b ⟨u,pack_lt ..⟩).read i hi)

theorem Ready.write (h : Ready x d n) :
    value (frame x 16)=(turn d (decide (n=0))).val := by
  rw [show 16=11+5 by decide,Ruler.add]
  exact Wheel.read (gate h.panel)

theorem Ready.copy (h : Ready x d (n+1)) : value (frame x 64640)=value (frame x 16) := by
  rw [h.tick.read,h.write,decide_eq_false (by omega)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Three.Probe.Distance.Wheel
