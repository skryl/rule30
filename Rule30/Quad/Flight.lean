import Rule30.Quad.Suffix

/-!
One unrestricted bit to the positive-speed carrier in fourteen ticks.
The receiver returns the same bit eight ticks after arrival.
-/
namespace Rule30.Quad.Flight
open Center Center.Cycle Center.Masks Center.Reverse
open Motion (Left Tape restrict words)
open ReturnMemory (Out outgoing departing)
open Packet Plan.Packed
open Compact (Suffix)

def block := 0x1216dd9
def send := Adapter.feed block 28 14
def schedule (b : Bool) :=
  if b then [false,true,true,true,true,false] else [false,false,true,true,true,true]
def active (b : Bool) := if b then 13 else 4
def finish (b : Bool) := if b then 4521 else 13

private theorem checked : ∀ b : Bool,
    let r := shrink 29 (join 1 28 block b.toNat) (schedule b)
    active b ≤ r.1 ∧ agree (active b) r.2 (finish b)=true ∧
    elapsed (schedule b)=14 ∧ 0<active b := by decide +kernel

variable {x : Row} {j : Int} {v : Tape} {a : Nat} {b : Bool}

set_option exponentiation.threshold 5000 in
private theorem conforms (h : Has x (j+1) (active b) (finish b)) :
    Out x j b := by
  cases b
  · have e : word x (j+1) 13 % 2^4 = 13 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_mod_two_pow]
      by_cases small : i<4
      · rw [decide_eq_true small,Bool.true_and,word_bit _ _ (by omega)]
        exact (h i small).symm
      rw [decide_eq_false small,Bool.false_and]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 13<2^4 by decide)
        (Nat.pow_le_pow_right (show 0<2 by decide) (by omega)))).symm
    rw [Out,Member,outgoing,if_neg (by decide),repeat_bit,
      decide_eq_true (show word x (j+1) 13 < 16 * 2^9 from short _ _ 13),
      Bool.true_and,show 16=2^4 by decide,e]
    decide
  have e : word x (j+1) 13 = 4521 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases small : i<13
    · rw [word_bit _ _ small]
      exact (h i small).symm
    have p := Nat.pow_le_pow_right (show 0<2 by decide) (show 13≤i by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short _ _ _) p),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 4521<2^13 by decide) p)]
  rw [Out,Member,outgoing,if_pos rfl,e,Nat.testBit_two_pow]
  decide

private theorem split (h : Left x j (send v)) :
    Has x (j-27) 28 block ∧ ∀ n, Preload.Before x (j-27) n (Preload.rewind block 14 v) := by
  have z := Adapter.written (x:=x) (j:=j+1) (n:=28) (a:=block)
    (v:=Preload.rewind block 14 v)
    (fun _ i _ => by rw [Int.add_sub_cancel]; exact h i)
  rwa [show j+1-↑(28:Nat)=j-27 by omega] at z

theorem transmit (h : Left x j (send v)) :
    Left (run x 14) (j-14) v ∧ Out (run x 14) (j-14) (x (j+1)) := by
  obtain ⟨m,p⟩ := split h
  constructor
  · intro i
    rw [show j-14-↑i=j-27+↑(14:Nat)-1-↑i by omega]
    exact Adapter.beat (p (i+1)) (fun _ hi => m _ (by omega)) i (by omega)
  have ext : Has x (j-27+↑(28:Nat)) 1 (x (j+1)).toNat := by
    intro i hi
    rw [show i=0 by omega, show j-27+↑(28:Nat)+↑(0:Nat)=j+1 by omega]
    cases x (j+1) <;> decide
  have z := checked (x (j+1))
  dsimp only at z
  have r := (shrink_sound (m.append ext) _ (Nat.lt_of_lt_of_le z.2.2.2 z.1)).replace z.1 z.2.1
  rw [z.2.2.1,show j-27+↑(14:Nat)=j-14+1 by omega] at r
  exact conforms r

def project (a : Nat) := evolve (join 1 28 block a) 14

theorem project_ok (h : Left x j (send v)) (s : Suffix x (j+1) a) :
    Suffix (run x 14) (j-14+1) (project a) := by
  have y := (Suffix.prepend (j:=j-27) (n:=28) (a:=a)
    (by rw [show j-27+↑(28:Nat)=j+1 by omega]; exact s) (split h).1).after 14
  rwa [show j-27+↑(14:Nat)=j-14+1 by omega] at y

def receive := words 8 213 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 7000000 in
private theorem valid (b : Bool) :
    outgoing b &&& Motion.scan 13 (mask 13 false b) receive = outgoing b :=
  by decide +revert +kernel

set_option maxHeartbeats 2000000 in
theorem deliver (h : Left x j (Motion.code v receive)) (r : Out x j b) :
    Left (run x 8) j v ∧ run x 8 (j+1)=b ∧
    ∀ i<8, run x i j=(213:Nat).testBit i := by
  have m := restrict r (valid b)
  obtain ⟨p,w⟩ := h.execute (show 0<13 by decide) m
  refine ⟨p,?_,?_⟩
  · change Member (run x 8) j 13 (mask 13 false b) at w
    have e : (word (run x 8) (j+1) 13).testBit 0=run x 8 (j+1) := by
      simpa using word_bit (run x 8) (j+1) (show 0<13 by decide)
    unfold Member at w
    cases b <;> simp only [mask,if_true,if_false,Bool.false_eq_true,full_bit,
      decide_eq_true (short _ _ _),zeroes_bit (show 0<13 by decide)
        (short _ _ _),Nat.testBit_xor,e] at w <;> simpa using w
  intro i hi
  have z := Probe.trace h (show 0<13 by decide) m i hi
  simpa only [receive,words,List.getElem_ofFn] using z

end Rule30.Quad.Flight
