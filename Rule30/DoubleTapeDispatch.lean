import Rule30.DoubleTapeWave

/-! A finite left-moving controller develops from one command.
Two eight-tick steps extend every forced prefix by one bit, with
one exception. The exceptional bit toggles at every step.
Which bit escapes synchronization depends on the command. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
open Ruler
open Rule30.Plan.Packed (ones ones_bit)
set_option Elab.async false

def pivot (q : Bool) : Nat := if q then 288 else 275

def packet : Bool → Bool → Nat
  | false,false => 0x13018be93f053b99ab84f04f43c0abdb4e6797c0f1c7e43b9837a6bea65d6c416fd3a57075722
  | false,true => 0x839119bbf053b99ab84f04f43c0abdb4e6797c0f1c7e43b9837a6bea65d6c416fd3a57075722
  | true,false => 0xa5e61301534c888c1a8fe7694ca5f1a51e7ce22c7363ff612a681341140c0817fa1b25f305ff
  | true,true => 0x1b93b1301534c888c1a8fe7694ca5f1a51e7ce22c7363ff612a681341140c0817fa1b25f305ff

def advance (z : Nat) := evolve (4882 ||| (z <<< 16)) 8

def snoc (z i : Nat) (b : Bool) := (z &&& ones i) ||| (b.toNat <<< i)

theorem pivot.bounds (q : Bool) : 275≤pivot q ∧ pivot q≤288 := by cases q <;> decide

theorem pattern (q p : Bool) :
    (packet q p).testBit 0=q ∧ (packet q p).testBit (pivot q)=p ∧
    advance (packet q p) &&& ones 305=packet q (!p) ∧
    packet q p &&& ones (pivot q)=packet q false &&& ones (pivot q) := by
  decide +revert +kernel

set_option maxHeartbeats 4000000 in
private theorem table (q p b : Bool) (i : Fin 305) :
    i.val≠0 → i.val≠pivot q →
      (advance (advance (snoc (packet q p) i.val b))).testBit i.val=(packet q p).testBit i.val := by
  decide +revert +kernel

variable {x : Row} {j : Int} {n z i : Nat} {q p : Bool}

theorem shared (q p r : Bool) (i : Nat) (hi : i<pivot q) :
    (packet q p).testBit i=(packet q r).testBit i := by
  have a := congrArg (fun z : Nat => z.testBit i)
    ((pattern q p).2.2.2.trans (pattern q r).2.2.2.symm)
  simpa only [Nat.testBit_and,ones_bit,decide_eq_true hi,Bool.and_true] using a

theorem read (f : Fits x j n z) (t i : Nat) (hi : i+2*t<n) :
    frame x t (j+i)=(evolve z t).testBit i := by
  let y : Row := fun u => z.testBit (u-j).toNat
  have pack : Packed y j z := by
    intro a
    unfold y
    rw [show (j+a-j).toNat=a by omega]
  rw [←pack.after]
  apply light_cone
  intro v _ _
  have e := f (v-j).toNat (by omega)
  rw [show j+↑(v-j).toNat=v by omega] at e
  exact e

theorem append (f : Fits x j n z) : Fits x j (n+1) (snoc z n (x (j+n))) := by
  intro i hi
  rw [snoc,Nat.testBit_or,Nat.testBit_and,ones_bit,Nat.testBit_shiftLeft]
  by_cases lt : i<n
  · simp only [decide_eq_true lt,Bool.and_true,f i lt,decide_eq_false (by omega : ¬n≤i),
      Bool.false_and,Bool.or_false]
  rw [show i=n by omega]
  cases x (j+n) <;> simp

theorem next (h : Tail x j) (f : Fits x j n z) : Fits (frame x 8) (j-16) n (advance z) := by
  have eq : Fits x (j-16+↑(16:Nat)) n z := by
    rw [show j-16+↑(16:Nat)=j by omega]
    exact f
  intro i hi
  exact read (h.head.1.join eq (by decide)) 8 i (by omega)

theorem step (h : Tail x j) (hi : n≤305) (f : Fits x j n (packet q p)) :
    Fits (frame x 8) (j-16) n (packet q (!p)) := by
  intro i lt
  rw [next h f i lt,←(pattern q p).2.2.1,Nat.testBit_and,ones_bit,
    decide_eq_true (by omega : i<305),Bool.and_true]

theorem extend (h : Tail x j) (f : Fits x j i (packet q p))
    (lo : i≠0) (hi : i<305) (ne : i≠pivot q) :
    Fits (frame x 16) (j-32) (i+1) (packet q p) := by
  rw [show 16=8+8 by rfl,Ruler.add,show j-32=j-16-16 by omega]
  intro u hu
  by_cases lt : u<i
  · have e := step h.next (n:=i) (by omega) (step h (by omega) f)
    rw [Bool.not_not] at e
    exact e _ lt
  rw [show u=i by omega,next h.next (next h (append f)) _ (by omega)]
  exact table _ _ _ ⟨i,hi⟩ lo ne

theorem choose (f : Fits x j (pivot q) (packet q p)) :
    ∃ r, Fits x j (pivot q+1) (packet q r) := by
  let r := x (j+pivot q)
  refine ⟨r,?_⟩
  intro i hi
  by_cases low : i<pivot q
  · exact (f i low).trans (shared _ _ _ _ low)
  rw [show i=pivot q by omega,(pattern q r).2.1]

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
