import Rule30.CopperGuardSentinelExample
import Rule30.CopperGuardSentinelPrefix

/-!
For the echo table, changing the last input bit has an exact
first disagreement at rank 32+48n when n symbols precede it.
That disagreement persists for every ordinary Rule 30 tick.
-/
namespace Rule30.Copper.GuardSentinel
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Binary (age body)

def leftPart (w : Word) := true::GuardFork.blocks (GuardFork.literal (program echo)) (guard w)
def lastPart (b : Bool) := GuardFork.blocks (GuardFork.literal (program echo)) (guard [b])
def rest (w : Word) := GuardFork.extra (program echo) (guard (w++[false])) true
def rank (w : Word) := 32+48*w.length
def cut (w : Word) := (base echo).tap (rank w)

theorem split (w : Word) (b : Bool) :
    input echo (w++[b])=leftPart w++(lastPart b++rest w) := by
  have z : GuardFork.cycle (program echo) (guard (w++[b]))=
      GuardFork.cycle (program echo) (guard (w++[false])) := by
    unfold GuardFork.cycle GuardFork.cost
    rw [length,length]
    simp
  conv => lhs;rw [input,GuardFork.input];arg 2;arg 1;rw [append,join]
  rw [List.append_assoc]
  simp only [leftPart,lastPart,rest,List.cons_append,GuardFork.extra,z]

theorem gapAge (w : Word) :
    age 0 (input echo (w++[true]))=age 0 (input echo (w++[false]))+2^rank w := by
  have h : (leftPart w).length=1+48*w.length := by
    rw [leftPart,List.length_cons,GuardFork.literalSize,GuardFork.cost,length,
      show GuardFork.span (program echo)=24 from rfl]
    omega
  have g : body (lastPart true)=body (lastPart false)+2^30 := by decide +kernel
  have f : (lastPart true).length=(lastPart false).length := by decide +kernel
  rw [split,split,age,age,Nat.pow_zero,Nat.one_mul,Nat.one_mul,
    Queue.Binary.appended,Queue.Binary.appended,Queue.Binary.appended,Queue.Binary.appended,
    f,g,show rank w=(leftPart w).length+30+1 by unfold rank;omega,Nat.pow_succ,Nat.pow_add _ _ 30]
  simp only [Nat.mul_add]
  omega

theorem aboveCut (w : Word) (b : Bool) :
    (socket echo (w++[b])).ray<cut w := by
  apply (base echo).decreasing
  change rank w<GuardFork.index (program echo) (guard (w++[b]))+1
  unfold rank GuardFork.index GuardFork.early GuardFork.cycle GuardFork.cost
  rw [length,List.length_append,show GuardFork.span (program echo)=24 from rfl]
  simp
  omega

theorem separates (w : Word) (t : Nat) :
    Rightmost (strip echo (w++[true]) t) (strip echo (w++[false]) t) (cut w) := by
  let n (b : Bool) := (socket echo (w++[b])).entry (input echo (w++[b]))
  have g : n true=n false+2^rank w := by
    have h : (socket echo (w++[true])).bias=(socket echo (w++[false])).bias := by
      change GuardBank.adjust (base echo) ((socket echo (w++[true])).command+1)=
        GuardBank.adjust (base echo) ((socket echo (w++[false])).command+1)
      rw [equalCommand echo (w++[true]) (w++[false]) (by simp)]
    unfold n GuardFork.Socket.entry
    rw [gapAge,h,Nat.add_assoc]
  have a : Rightmost ((base echo).row (n true)) ((base echo).row (n false)) (cut w) := by
    rw [g];exact (base echo).front _ _
  have c (b : Bool) (s : Nat) :
      strip echo (w++[b]) s=Ruler.frame ((socket echo (w++[b])).seed (input echo (w++[b]))) s := by
    funext i
    rw [strip,seed,socket,GuardFork.physical]
    rfl
  have d (b : Bool) (i : Int) (h : cut w≤i) :
      (socket echo (w++[b])).seed (input echo (w++[b])) i=(base echo).row (n b) i :=
    GuardFork.Socket.above _ _ _ (Int.le_trans (Int.le_of_lt (aboveCut w b)) h)
  rw [c,c]
  apply Ruler.front
  constructor
  · rw [d _ _ (Int.le_refl _),d _ _ (Int.le_refl _)]
    exact a.1
  intro i l
  rw [d _ _ (Int.le_of_lt l),d _ _ (Int.le_of_lt l)]
  exact a.2 i l

end Rule30.Copper.GuardSentinel
