import Rule30.CompassQueueFlareCutSignal
import Rule30.CompassQueueFlareEdit
import Rule30.CompassQueueFlarePortReady

/-! The intervention occurs two or four ticks after the original
Relay contact. The choice depends only on the parity of the trial.
Each comparison restarts from one physical bit flip. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut
open Bell.Crest.Scan.Relay (Contact)
open Packet (Has evolve)
open Center.Reverse (word)

def lag (b : Bool) := if b then 4 else 2
def pin (b : Bool) : Int := 12-↑(lag b)
def cut (x : Row) (b : Bool) := Copy.flip (run x (lag b)) (pin b)

def rowBits (v : Nat) := Plan.Packed.join 1 29 0x7373290 v
def offset (b : Bool) := 32-2*lag b
def switched (b : Bool) (v : Nat) := evolve (rowBits v) (lag b) ^^^ 2^offset b

variable {x : Row} {b q : Bool} {n v : Nat}

theorem extent (b : Bool) : lag b≤4 := by cases b <;> decide

theorem prepare (h : Base x 9 47) (n : Nat) :
    Has x (-20) (29+n) (rowBits (word x 9 n)) := by
  have e : ∀ i : Fin 29,(0x7373290 : Nat).testBit i.val=bit (18+↑i.val) := by
    decide +kernel
  have w : Has x (-20) 29 0x7373290 := by
    intro i l
    rw [h _ (by omega),show 47+(-20+↑i-9)=18+↑i by omega]
    exact e ⟨i,l⟩
  apply w.append
  exact fun i l => Center.word_bit x 9 l

theorem flipBit (h : Base x 9 47) (b : Bool) (n : Nat) :
    Has (cut x b) (-20+↑(lag b)) (29+n-2*lag b) (switched b (word x 9 n)) := by
  have g := extent b
  have e := (prepare h n).after (lag b) (m:=29+n-2*lag b) (by omega)
  intro i hi
  rw [switched,Nat.testBit_xor,e i hi,Nat.testBit_two_pow,offset,cut,Copy.flip,pin]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem chip {a j : Int} {m r : Nat} (h : Has x a n v) (e : a+↑r=j) (u : r+m≤n) :
    word x j m=(v >>> r)%2^m := by
  apply packedWord
  intro i l
  rw [Nat.testBit_shiftRight,h _ (by omega)]
  congr 1
  omega

theorem read (h : Contact x q) (b : Bool) :
    run x (lag b) (pin b)=(q ^^ b) := by
  have e : ∀ q b : Bool,(evolve (rowBits (8*q.toNat)) (lag b)).testBit (offset b)=
      (q ^^ b) := by decide +kernel
  have g := extent b
  have u := (prepare h.1 4).after (lag b) (m:=33-2*lag b) (by omega)
    (offset b) (by unfold offset;omega)
  rw [h.2,e,show -20+↑(lag b)+↑(offset b)=pin b by unfold offset pin;omega] at u
  exact u.symm

theorem baseRun {a p : Int} (h : Base x a p) (n : Nat) :
    Base (run x n) (a-↑n) (p+38*↑n) := by
  induction n with
  | zero => simpa [run] using h
  | succ n ih =>
    have g := ih.next (d:=true) (.inl rfl)
    rw [show back true=1 from rfl,show a-↑n-1=a-↑(n+1:Nat) by omega,
      show p+38*↑n+39-1=p+38*↑(n+1:Nat) by omega] at g
    exact g

theorem openWest (h : Contact x q) : Base x 12 50 := by
  intro i l
  by_cases v : i<9
  · rw [h.1 i v];congr 1;omega
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=9+↑k := ⟨(i-9).toNat,by omega⟩
  have e : ∀ q : Bool,∀ j : Fin 3,(8*q.toNat).testBit j.val=bit (47+↑j.val) := by
    decide +kernel
  rw [←Center.word_bit x 9 (show k<4 by omega),h.2,show (50:Int)+(9+↑k-12)=47+↑k by omega]
  exact e q ⟨k,by omega⟩

theorem west (h : Contact x q) (b : Bool) :
    Base (cut x b) (pin b) (50+38*↑(lag b)) := by
  intro i l
  rw [cut,Copy.flip,if_neg (by omega)]
  exact baseRun (openWest h) (lag b) i l

theorem forcedWave (h : Contact x true) (b : Bool) :
    Wave (cut x b) (site 0) (lag b) := by
  have e : ∀ b : Bool,∀ i : Fin 8,
      (flight (lag b%26)).testBit
        ((switched b (8+16*i.val) >>> (29-lag b-lag b/2))%32)=true := by
    decide +kernel
  have g := extent b
  have a : Wave (cut x b) (site 0) (lag b) := by
    rw [Wave,center,show site 0=9 by decide]
    refine ⟨?_,?_⟩
    · intro i hi
      rw [west h b i (by unfold pin;omega)]
      unfold pin phase
      congr 1
      omega
    rw [chip (flipBit h.1 b 7) (r:=29-lag b-lag b/2) (by omega) (by omega)]
    have u : word x 9 7%16=8 := (Port.shrink x 9 7 4 (by decide)).trans h.2
    have r : word x 9 7<128 := Center.Reverse.short ..
    have z := e b ⟨word x 9 7/16,by omega⟩
    dsimp only at z
    rw [show 8+16*(word x 9 7/16)=word x 9 7 by omega] at z
    exact z
  exact a

theorem forced (h : Contact x true) (b : Bool) :
    first (cut x b) (18-lag b) :=
  (forcedWave h b).signal (by have := extent b;unfold flightTime;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Cut
