import Rule30.BobbinLogicTailPrimeAmplifier
import Rule30.BobbinLogicTailPrimeRotorLive

/-!
The stationary word and its answer bit for any five-state input with
count 20*k. k may be unbounded. A finite clipping bound is uniform
in the label. There is no evaluation of the label in the initializer.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Rotor.Terminal
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rule30.Selector.Weighted.Receiver (period)
open Rule30.Selector.Weighted.Receiver.Live (bell alarm fires)

set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8000

def extent (n b : Nat) := n+100344+168*b
def origin (n u : Nat) := n+25280+u
def date (q : Nat) := 64080+168*q

def clip (x : Tape) (n b u : Nat) : Tape :=
  fun j => if j≤extent n b then steps x u j else false

def board (x : Tape) (n b u : Nat) : Row :=
  fun p => RingScan.row (clip x n b u) (p-↑(origin n u))

def First (y : Row) (t : Nat) := bell.fires (Rule30.run y t) ∧
  ∀s<t,¬bell.fires (Rule30.run y s)

variable {x : Tape} {n b u j t q k : Nat} {i : Fin 5}

theorem exterior (x : Tape) (n b u : Nat) (p : Int)
    (e : p<↑(origin n u)-↑(extent n b) ∨ ↑(origin n u)<p) :
    board x n b u p=false := by
  rw [board,RingScan.row,clip]
  split
  · rfl
  exact if_neg (by omega)

private theorem translated (x : Tape) (n b u t : Nat) (p : Int) :
    Rule30.run (board x n b u) t p=
      Rule30.run (RingScan.row (clip x n b u)) t (p-↑(origin n u)) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih]
    congr 2 <;> omega

theorem tap (x : Tape) (n b u t : Nat) (p : Int) (l : j≤extent n b)
    (e : p-↑(origin n u)=↑t-↑j) :
    Rule30.run (board x n b u) t p=steps x (u+t) j := by
  rw [translated,e,steps_add]
  have v : steps (steps x u) t j=steps (clip x n b u) t j :=
    Machine.Fixed.tickSame (n:=extent n b+1) (fun r e => (if_pos (by omega)).symm) t j (by omega)
  rw [v]
  exact Machine.ordinary _ _ _

private theorem unbroken (hn : 2≤n) (h : Running x n (5*q) false) (d : drop x n=entrance)
    (l : t<date q) :
    steps x t (n+36250+t)=steps x t (n+36250+t+14) := by
  unfold date at l
  by_cases m : t≤17268
  · have v : drop x (n+18844)=stock := by
      rw [Rec.split,d,Rule30.Selector.Weighted.Receiver.tail]
    exact Rule30.Selector.Weighted.Receiver.period v (by omega)
  obtain ⟨a,e⟩ := Nat.exists_eq_add_of_le (show 17268≤t by omega)
  have g := (feed hn h d).event 316 (t:=a) (by omega)
  rw [←steps_add,e.symm,show n+27524+(714+80*316)+a=n+36250+t by omega] at g
  apply Classical.byContradiction
  intro r
  have := g.mp r
  omega

private theorem printed (hn : 2≤n) (h : Running x n (5*q) false) (d : drop x n=entrance)
    (l : q≤b) (e : u+t=date q) :
    bell.fires (Rule30.run (board x n b u) t) := by
  intro j
  let r : Fin 15 := ⟨14-j.val,by omega⟩
  have s : j.val<15 := j.isLt
  have z : ∀k : Fin bell.pattern.length,
      mark.testBit (14-k.val)=bell.pattern.get k := by decide +kernel
  have v := (feed hn h d).print 316 r
  rw [←steps_add] at v
  have a : bell.start= -10984 := rfl
  unfold date at e
  rw [tap (j:=n+27524+2022+168*q+224*316+r.val) x n b u t (bell.start+↑j.val)
      (by unfold extent;omega) (by unfold origin r;simp only [a];omega),
      show u+t=17268+(1308+168*q+144*316) by omega]
  exact v.trans (z j)

private theorem absent (hn : 2≤n) (h : Running x n (5*q) false) (d : drop x n=entrance)
    (l : q≤b) (e : u+t<date q) :
    ¬bell.fires (Rule30.run (board x n b u) t) := by
  intro o
  have z := alarm _ o
  have v := unbroken hn h d e
  unfold date at e
  rw [fires,tap (j:=n+36250+(u+t)) x n b u t (-10970) (by unfold extent;omega)
    (by unfold origin;omega),tap (j:=n+36250+(u+t)+14) x n b u t (-10984) (by unfold extent;omega)
    (by unfold origin;omega)] at z
  exact z v

theorem first (hn : 2≤n) (h : Running x n (5*q) false) (d : drop x n=entrance)
    (l : q≤b) (a : u≤date q) (t : Nat) :
    First (board x n b u) t ↔ u+t=date q := by
  constructor
  · rintro ⟨g,k⟩
    by_cases e : u+t<date q
    · exact False.elim (absent hn h d l e g)
    by_cases y : u+t=date q
    · exact y
    exact False.elim (k (date q-u) (by omega) (printed hn h d l (by omega)))
  · intro e
    exact ⟨printed hn h d l e,fun s r => absent hn h d l (by omega)⟩

theorem answer (hn : 2≤n) (h : Running x n (5*q) false) (d : drop x n=entrance)
    (l : q≤b) (e : First (board x n b u) t) (f : Fin 16) (a : u≤date q) :
    Rule30.run (board x n b u) t (-8948-↑(Table.pin f))=f.val.testBit (q%4) := by
  have g := (first hn h d l a t).mp e
  have p := Table.inside f
  have v := (feed hn h d).table 316 f
  rw [←steps_add] at v
  unfold date at g
  rw [tap (j:=n+27524+224*316+(168*q+Table.pin f)) x n b u t (-8948-↑(Table.pin f))
      (by unfold extent;omega) (by unfold origin;omega),
      show u+t=17268+(1308+168*q+144*316) by omega]
  exact v

def layout := tape (Amplifier.chain 5) entrance
def result (k : Nat) (i : Fin 5) := 4*k+8+(Amplifier.test i).toNat
def readout (x : Tape) (n k : Nat) := board x (n+756) (4*k+9) 0

theorem value (hn : 2≤n) (h : Weight.State x n (20*k) i)
    (d : drop x n=layout) :
    Running x (n+756) (5*result k i) false ∧ drop x (n+756)=entrance := by
  have g := Amplifier.release (s:=entrance) 5 hn h d
  rw [show 5*result k i=20*k+Amplifier.gain 5 i by
    unfold result Amplifier.gain;omega]
  exact g

theorem select (hn : 2≤n) (h : Weight.State x n (20*k) i)
    (d : drop x n=layout) (t : Nat) :
    First (readout x n k) t ↔ t=date (result k i) := by
  obtain ⟨g,r⟩ := value hn h d
  have u : result k i≤4*k+9 := by unfold result;cases Amplifier.test i <;> simp
  rw [readout,first (by omega) g r u (Nat.zero_le _),Nat.zero_add]

theorem low (z : Nat) (v : Bool) :
    Nat.testBit 10 ((4*z+v.toNat)%4)=v := by
  rw [show (4*z+v.toNat)%4=v.toNat by cases v <;> simp <;> omega]
  cases v <;> rfl

theorem decision (hn : 2≤n) (h : Weight.State x n (20*k) i)
    (d : drop x n=layout) (e : First (readout x n k) t) :
    Rule30.run (readout x n k) t (-8953)=decide (i=2) := by
  obtain ⟨g,r⟩ := value hn h d
  have u : result k i≤4*k+9 := by unfold result;cases Amplifier.test i <;> simp
  have v := answer (u:=0) (by omega) g r u e 10 (Nat.zero_le _)
  rw [show -8948-↑(Table.pin 10)=(-8953:Int) by decide,←readout] at v
  rw [v,show result k i=4*(k+2)+(Amplifier.test i).toNat by unfold result;omega]
  exact low _ _

end Field.Pair.Prime.Rotor.Terminal
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
