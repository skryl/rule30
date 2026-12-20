import Rule30.BobbinLogicReturnWingsClear

/-! One generated register selects the update of arbitrarily many
others. This file certifies the histories at the two kinds of
registers, independently of the words occupying their gaps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack
open Drift (Sends)
open Action (act rep)
set_option Elab.async false
set_option maxRecDepth 19000
set_option maxHeartbeats 4600000

def point : Bool → Tape
  | false => [1,3,0,0]
  | true => [4,2,2,3]

def headOut : Bool → Tape
  | false => [2,2,2,0]
  | true => [0,3,4,2]

def drain : Bool → Tape
  | false => [0,0,1,2,4,1,3,4,2,3,1,3,3,4,0,1,4,1,0,0]
  | true => [3,3,3,1,3,3,4,1,1,0,0,1,4,3,1,2,0,0,0,0]

def headRest : Bool → Tape
  | false => [4,2,0,4,3,4,0,2,1,1,3,2,2,1,1,2,3,4,0,0]
  | true => [2,2,1,0,0,1,2,1,1,1,1,0,3,0,4,0,3,1,0,0]

def lane : Bool → Tape
  | false => [2,2,2,0]
  | true => [0,1,4,4]

def wash : Bool → Tape
  | false => [1,0,4,2,2,3,4,4,1,2,4,1,3,0,1,4,1,1,0,1]
  | true => [4,1,2,2,2,1,2,0,0,2,0,1,4,1,4,0,0,4,1,4]

def pulse : Bool → Tape
  | false => [3,3,3,0]
  | true => [1,0,2,3]

def storeRest : Bool → Tape
  | false => [2,4,2,0,3,3,4,2,1,2,1,4,1,1,4,3,3,2,1,1]
  | true => [1,0,3,1,3,3,2,3,4,0,1,3,4,1,2,2,4,1,3,2]

def centre : Bool → Tape
  | false => [1,0,3,2,0,4,0,1,0,4,0,4,1,3,1,4,0,1,1,4,2,1,1,1]
  | true => [4,0,1,3,2,4,0,0,0,0,0,1,0,4,1,4,0,0,0,1,1,1,1,1]

def low (b : Bool) := if b then 3 else 0
def gain (b : Bool) := if b then 5 else 2
def before (b : Bool) := if b then 4 else 0
def after (b : Bool) := if b then 1 else 2

def field (u : Tape) (f g : Bool → Tape) (b : Bool) := u ++ (f b ++ g b)
def home (k : Nat) := rep H (k+1) ++ [3]
def middle (k : Nat) := rep L (k+1) ++ [1]
def question (b : Bool) : Tape := 0 :: (point b).take 3
def origin (front : Bool) (k : Nat) := if front then middle k else home k
def signal (front : Bool) := if front then headOut else pulse
def rest (front : Bool) := if front then headRest else storeRest

def start (k : Nat) := field (home k) question drain
def inside (k : Nat) := field (middle k) lane wash
def port (k : Nat) (front : Bool) := field (origin front k) (signal front) (rest front)

def count (k n : Nat) := n+3*(k+1)
def Hits (k m : Nat) (b : Bool) := count k m % 5=low b
def update (k n : Nat) (b : Bool) := count k n+gain b

theorem writers (k : Nat) (m : Nat) :
    Sends (rep H k) (left m) (rep L k) (left (m+3*k)) ∧
    Sends (rep L k) (right m) (rep H k) (right (m+3*k)) := by
  induction k generalizing m with
  | zero => exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  | succ k ih =>
    have a : Sends H (left m) L (left (m+3)) := (push m).thenRun (pass _)
    have b : Sends L (right m) H (right (m+3)) := (pass m).thenRun (push _)
    rw [rep,rep,show m+3*(k+1)=m+3+3*k by omega]
    exact ⟨a.thenRun (ih (m+3)).1,b.thenRun (ih (m+3)).2⟩

def part (p : Digit) (w : Tape) := (Exact.sendFast p w).ones
def readHead (m : Nat) := part 3 A ++ Reel.ticks 3 m ++ part 1 B

theorem head_formed (m : Nat) : Sends [3] (left m) [1] (readHead m) := by
  have a : Sends [3] A [1] (part 3 A) := by apply Reel.sound;decide +kernel
  have z : Sends [1] [1] [1] [3] := ⟨rfl,rfl⟩
  have c : Sends [1] B [1] (part 1 B) := by apply Reel.sound;decide +kernel
  exact (a.join (Reel.copies z m)).join c

theorem dispose (b : Bool) :
    Sends (question b ++ drain b) (readHead (low b)) (headOut b ++ headRest b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem disposeAll {b : Bool} {m : Nat} (e : m%5=low b) :
    Sends (question b ++ drain b) (readHead m) (headOut b ++ headRest b) [] := by
  have g (v : Nat) : Sends (question b ++ drain b) (readHead (low b + 5*v))
      (headOut b ++ headRest b) [] := by
    induction v with
    | zero => exact dispose b
    | succ v ih =>
      have h := Choice.gone3
        (act (part 3 A ++ Reel.ticks 3 (low b + 5*v)) (question b ++ drain b))
        (by intro t;have u := congrArg List.length t;rw [Action.length] at u
            cases b <;> contradiction)
      rw [Nat.mul_succ,←Nat.add_assoc,readHead,Reel.ticks_add,
          ←List.append_assoc _ (Reel.ticks 3 (low b + 5*v))]
      exact Choice.insert h ih
  have h := g (m/5)
  rw [←e,Nat.mod_add_div] at h
  exact h

theorem head {b : Bool} {k m : Nat} (e : Hits k m b) :
    Sends (start k b) (left m) (port k true b) [] :=
  (((writers (k+1) m).1).thenRun (head_formed _)).thenRun (disposeAll e)

def readStore (n : Nat) := part 1 C ++ Reel.ticks 2 n ++ part 1 D

theorem store_formed (n : Nat) : Sends [1] (right n) [3] (readStore n) := by
  have a : Sends [1] C [1] (part 1 C) := by apply Reel.sound;decide +kernel
  have z : Sends [1] [2] [1] [2] := ⟨rfl,rfl⟩
  have c : Sends [1] D [3] (part 1 D) := by apply Reel.sound;decide +kernel
  exact (a.join (Reel.copies z n)).join c

theorem retained (b : Bool) (n : Nat) :
    Sends (lane b ++ wash b) (readStore n) (pulse b ++ storeRest b)
      (Reel.ticks 2 (n+gain b)) := by
  have x : Sends (lane b ++ wash b) (part 1 C) (centre b) (Reel.ticks 2 (before b)) := by
    apply Reel.sound;cases b <;> decide +kernel
  have y : Sends (centre b) [2] (centre b) [2] := by
    apply Reel.sound;cases b <;> decide +kernel
  have z : Sends (centre b) (part 1 D) (pulse b ++ storeRest b)
      (Reel.ticks 2 (after b)) := by
    apply Reel.sound;cases b <;> decide +kernel
  rw [show n+gain b=before b+n+after b by cases b <;> simp [gain,before,after] <;> omega]
  simpa only [readStore,Reel.ticks_add,List.append_assoc] using (x.join (Reel.copies y n)).join z

theorem store (k n : Nat) (b : Bool) :
    Sends (inside k b) (right n) (port k false b) (Reel.ticks 2 (update k n b)) :=
  (((writers (k+1) n).2).thenRun (store_formed _)).thenRun (retained b _)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack
