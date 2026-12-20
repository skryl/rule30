import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteCell

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The data site is read again when the marker arrives. Every
pending pulse makes it high at the later strobe. At the last
visit the live carry is written there instead.
-/

namespace Field.Write.Gate
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d z : Bool}

def signal (c z : Bool) := c || !z
def lead (b : Bool) := (digits (if b then "21212212120021212" else "21212212120021220")).reverse
def rest (c z : Bool) := digits (if z then (if c then "220122012" else "200212") else "21212")
def first (c z : Bool) := (lead (signal c z)).reverse++rest c z
def prior := (digits "20021220122020021").reverse
def remain := (digits "2201220").reverse
def present (b : Bool) : Nat := if b then 0x12c13 else 0x12c10
def low : Nat := 0x18ba8
def high : Nat := 0x1f178

private theorem beginning (c z : Bool) :
    examine 15 low [] (firstTrace c z) (first c z)=true := by
  cases c <;> cases z <;> decide +kernel

private theorem upper (c z : Bool) :
    examine 15 high [] (first c z) prior.reverse=true := by
  cases c <;> cases z <;> decide +kernel

private theorem chunks (p : drop x n=load true s) :
    Window x n 17 low.testBit ∧ Window x (n+17) 17 high.testBit ∧ drop x (n+34)=s := by
  rw [load] at p
  obtain ⟨w,t⟩ := Stage.unpack p
  have a (r : Fin 17) : (code true).testBit r.val=low.testBit r.val := by
    decide +revert +kernel
  have u (r : Fin 17) : (code true).testBit (17+r.val)=high.testBit r.val := by
    decide +revert +kernel
  refine ⟨fun j l => (w _ (by omega)).trans (a ⟨j,l⟩),?_,t⟩
  intro j l
  rw [Nat.add_assoc,w _ (by omega)]
  exact u ⟨j,l⟩

theorem arrive (hn : 2≤n) (h : Future x n (firstTrace c z)) (p : drop x n=load true s) :
    let y := steps x 17
    Future y (n+17) (rest c z) ∧
    Window y (n+17) 17 (present (signal c z)).testBit ∧
    drop y (n+34)=fillTrace prior s := by
  obtain ⟨w,t,a⟩ := chunks p
  have l : 4≤(firstTrace c z).length := by cases c <;> cases z <;> decide
  have m : 4≤(first c z).length := by cases c <;> cases z <;> decide
  have b := beginning c z
  have u := upper c z
  rw [past_irrelevant l _ _ _ (trace x n 4)] at b
  rw [past_irrelevant m _ _ _ (trace x (n+17) 4)] at u
  have y := examine_ok (l:=15) hn w rfl h b
  have v := examine_ok (l:=15) (by omega) t rfl y u
  rw [first] at y
  obtain ⟨e,g⟩ := Live.split y
  have r : (lead (signal c z)).length=17 := by cases signal c z <;> rfl
  rw [At,r] at e
  rw [r] at g
  have f : trace (steps x 17) (n+34) 17=prior := by
    rw [Future,List.reverse_reverse,List.length_reverse,Nat.add_assoc] at v
    exact v
  dsimp only
  refine ⟨g,?_,?_⟩
  · intro j hj
    change drop (steps x 17) (n+17) j=_
    rw [Repeat.before,e]
    have q := fillLocalMany (x:=drop x (n+17)) (y:=high.testBit) t (lead (signal c z)) j hj
    have o (b : Bool) (r : Fin 17) : (Repeat.manyBits (lead b) high).testBit r.val=
        (present b).testBit r.val := by decide +revert +kernel
    rw [q,Repeat.many_ok]
    exact o _ ⟨j,hj⟩
  rw [Repeat.before,f,a]

theorem read (hn : 2≤n) (h : Running x n i c) (p : drop x n=slot true s) :
    steps x 17 (n+17)=signal c (i==0) := by
  have r := (arrive (s:=prefixTape suffix s) hn (headTrace h) p).2.1 0 (by decide)
  rw [Nat.add_zero] at r
  rw [r]
  cases signal c (i==0) <;> rfl

end Field.Write.Gate

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
