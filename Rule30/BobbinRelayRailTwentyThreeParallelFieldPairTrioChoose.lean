import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioWords

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Use the third label to select one of two arbitrary natural
rewards. During each eight-zero group, label two earns four
extra pulses relative to either ordinary label. A single final
literal controls the next marker independently of the reward.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Words

theorem append (w v : List Bool) (a : Mode) :
    target (w++v) a=target v (target w a) ∧
    total (w++v) a=total w a+total v (target w a) := by
  induction w generalizing a with
  | nil => simp [target,total]
  | cons b w ih =>
    have q := ih (change (!b) a)
    rw [List.cons_append,target,total,target,total,q.1,q.2]
    exact ⟨rfl,by omega⟩

def quiet : Nat → List Bool
  | 0 => []
  | j+1 => parse "00000000" ++ quiet j

theorem size (j : Nat) : (quiet j).length=8*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [quiet,List.length_append,show (parse "00000000").length=8 from rfl,ih,Nat.mul_succ,Nat.add_comm]

def lane (a : Mode) := if a=2 then 120 else 116

theorem reward (j : Nat) (a : Mode) : target (quiet j) a=a ∧ total (quiet j) a=lane a*j := by
  have g : ∀a : Mode,target (parse "00000000") a=a ∧ total (parse "00000000") a=lane a :=
    by decide +kernel
  induction j with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    rw [quiet,(append _ _ _).1,(append _ _ _).2,(g a).1,(g a).2,ih.1,ih.2,Nat.mul_succ,Nat.add_comm]
    exact ⟨rfl,rfl⟩

def word (r u v : Nat) (t : Bool) :=
  quiet r ++ (true :: (quiet u ++ (false :: true :: true :: (quiet v ++ [t,true]))))

def select (u v : Nat) (b : Bool) := if b then v else u
def periods (m : Nat) := 88+116*m
def rays (m : Nat) := 260*(6+8*m)
def duration (m : Nat) := 12*periods m

theorem length (r u v : Nat) (t : Bool) : (word r u v t).length=6+8*(r+u+v) := by
  simp only [word,List.length_append,List.length_cons,List.length_nil,size]
  omega

theorem computed (r u v : Nat) (t b : Bool) :
    target (word r u v t) (mode b)=mode (b ^^ t) ∧
    total (word r u v t) (mode b)=periods (r+u+v)+4*select u v b := by
  simp only [word,(append _ _ _).1,(append _ _ _).2,(reward _ _).1,(reward _ _).2,
    target,total]
  cases b <;> cases t <;> simp [lane,price,mode,change,periods,select] <;> omega

def choose (r u v : Nat) (t : Bool) (s : Tape) :=
  setup (word r u v t) (periods (r+u+v)) s

variable {u v : Nat} {t : Bool}

theorem act (hn : 2≤n) (h : Running x n (4*i) b) (d : drop x n=choose r u v t s) :
    Running (steps x (duration (r+u+v))) (n+rays (r+u+v)) (4*(i+select u v b)) (b ^^ t) ∧
    drop (steps x (duration (r+u+v))) (n+rays (r+u+v))=s := by
  have f : 4*i+total (word r u v t) (mode b)=periods (r+u+v)+4*(i+select u v b) := by
    rw [(computed _ _ _ _ _).2]
    omega
  rw [choose] at d
  have a := receive hn (connector.mpr h) d f
  rw [length,(computed _ _ _ _ _).1,connector] at a
  exact a

end Words

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
