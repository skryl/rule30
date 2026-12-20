import Rule30.GridRevisitPhaseForkWakeTableInput
import Rule30.GridRevisitPhaseForkScript

/-!
Three independently loaded records. The first bit A contributes to the
delay twice. After one XOR the register A XOR B contributes four times.
A reset and a fresh load replace the register with C without erasing
either contribution. Sixteen selector settings give C AND f(A,B) for
every binary Boolean function f. The timing still contains the unbounded
query index.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Table.Logic
open HiddenFollow HiddenFollow.Phase HiddenTile
open Pair (Bits)
open Ruler (frame)
open Half (parity time)
set_option maxRecDepth 3072
set_option maxHeartbeats 1000000

def ask (k : Nat) : Bits := fun i => decide (i=4*k)
def word (k : Nat) (a : Bool) : Bits := fun i => ask k i && a
def ops (b : Bool) : Bits := fun i => decide (i=1) && b
def jobs (c : Bool) : List Fetch.Job := [⟨[],.load false⟩,⟨[],.load c⟩]
def initial (k : Nat) (a b : Bool) := Xor.machine (ask k) (word k a) (ops b)
def chain (k : Nat) (a b c : Bool) := Fetch.place (initial k a b) (-27555) 449 (jobs c)
def machine (k : Nat) (a b c : Bool) := connect (chain k a b c) (-54395) 475 52447
def index (a b : Bool) := (!a).toNat+2*(!(a ^^ b)).toNat
def number (k : Nat) (a b : Bool) := 1080*k+2*index a b
def label4 (a b c d : Bool) : Mask :=
  ⟨(a.toNat+2*b.toNat+4*c.toNat+8*d.toNat)%16,by omega⟩
def table (f : Bool → Bool → Bool) :=
  label4 (f true false) (f false true) (f true true) (f false false)

theorem first (k : Nat) : Delay.Latch.First (ask k) (4*k) :=
  ⟨decide_eq_true rfl,fun _ l => decide_eq_false (by omega)⟩

theorem starts (k : Nat) (a b c : Bool) :
    Fetch.Signal (chain k a b c) (-27555) 449
      (32311+34*(1080*k+2*(!a).toNat+3*(!(a ^^ b)).toNat)) (a ^^ b) := by
  have z := Half.computed (word k a) (ops b) (first k) 5
  have r : word k a (4*k)=a := by simp [word,ask]
  have e : Half.count (4*k) (word k a) (ops b) 5=
      1080*k+2*(!a).toNat+3*(!(a ^^ b)).toNat := by
    rw [Half.count,r]
    have s : Xor.charge a (ops b) 5=2*(!a).toNat+3*(!(a ^^ b)).toNat := by
      cases a <;> cases b <;> decide
    omega
  have g : Half.data (4*k) (word k a) (ops b) 5=(a ^^ b) := by
    rw [Half.data,r]
    cases a <;> cases b <;> decide
  rw [e,g] at z
  exact transport z (by
    intro i l
    change -27555≤i at l
    simp only [chain,jobs,Fetch.place,if_pos l]
    rfl)

theorem pulse (k : Nat) (a b c : Bool) :
    Fetch.Signal (chain k a b c) (-54395) 475 (52447+34*number k a b) c := by
  have v := (Fetch.placed (initial k a b) (-27555) 449 (jobs c)).arrive (starts k a b c)
  have e : Fetch.elapsed (a ^^ b) (jobs c)=20136+34*(!(a ^^ b)).toNat := by
    cases a <;> cases b <;> cases c <;> decide
  have g : Fetch.value (a ^^ b) (jobs c)=c := by
    cases a <;> cases b <;> cases c <;> decide
  rw [e,g,show 32311+34*(1080*k+2*(!a).toNat+3*(!(a ^^ b)).toNat)+
    (20136+34*(!(a ^^ b)).toNat)=52447+34*number k a b by unfold number index;omega] at v
  rw [show Fetch.space (jobs c)=26840 by cases c <;> decide,
      show (jobs c).length=2 by rfl,show (-27555:Int)-↑(26840:Nat)= -54395 by decide] at v
  exact v

theorem pins (k : Nat) (a b c : Bool) (m : Mask) :
    let x := machine k a b c m
    x (Fork.data 0 (4*k))=(!a) ∧ x (-9055)=b ∧ x (-48781)=c := by
  dsimp only [machine]
  have w : -27555≤Fork.data 0 (4*k) := by unfold Fork.data home;omega
  rw [east _ (by omega),east _ (by decide),east _ (by decide)]
  refine ⟨?_,?_,?_⟩
  · simp only [chain,jobs,Fetch.place,if_pos w]
    have g := ((Fork.loaded 0 (Xor.stock (ops b)) (ask k) (word k a)).raw (4*k)).2
    rw [show word k a (4*k)=a by simp [word,ask]] at g
    exact g
  · simp only [chain,jobs,Fetch.place,if_pos (show (-27555:Int)≤ -9055 by decide)]
    exact (Xor.pin (ask k) (word k a) (ops b) 1).trans (by simp [ops])
  · have g := (Fetch.placed (initial k a b) (-27555) 449 (jobs c)).2.2.2.1
    have w := g 5614 (by cases c <;> decide)
    cases c <;> exact w.trans (by decide +kernel)

theorem encoded (f : Bool → Bool → Bool) (a b : Bool) :
    (table f).val.testBit (index a b)=f a b := by
  have e : ∀r s u v : Bool,
      (label4 r s u v).val.testBit 0=r ∧ (label4 r s u v).val.testBit 1=s ∧
      (label4 r s u v).val.testBit 2=u ∧ (label4 r s u v).val.testBit 3=v := by decide
  have g := e (f true false) (f false true) (f true true) (f false false)
  cases a <;> cases b
  · exact g.2.2.2
  · exact g.2.1
  · exact g.1
  · exact g.2.2.1

theorem compute (k : Nat) (a b c : Bool) (f : Bool → Bool → Bool) :
    let x := machine k a b c (table f)
    let t := 55156+36720*k+68*index a b
    frame x (t-271) (-57623)=c ∧
    frame x t (-57960)=(c && f a b) := by
  have v := report (connected (pulse k a b c) (table f))
  have l : index a b<4 := by cases a <;> cases b <;> decide
  have e : parity (number k a b)=false := by
    rw [parity,decide_eq_false (by unfold number;omega)]
  have g : (address (number k a b)).val=index a b := by
    dsimp only [address,number];omega
  have z := v.2.2.2.2
  rw [read,e,g,encoded,show 52447+2438+time (number k a b)+42=
      55156+36720*k+68*index a b by unfold time number;omega] at z
  have r := v.2.1
  rw [show 52447+2438+34*number k a b=55156+36720*k+68*index a b-271 by unfold number;omega] at r
  exact ⟨r,by simpa only [Bool.not_false,Bool.and_true] using z⟩

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Table.Logic
