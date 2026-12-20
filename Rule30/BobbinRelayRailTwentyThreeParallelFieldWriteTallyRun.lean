import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteTallyHead
import Rule30.BobbinRelayRailTwentyThreeParallelFieldWriteTallyPaths

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
At every incoming pulse count the next marker has the
calculated carry, with a delay of 18, 19 or 20 new pulses.
No condition is placed on the western continuation.
-/

namespace Field.Write.Tally
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k : Nat} {b c d sub : Bool}


theorem join (a : Distance x n i) (g : Distance (steps x (12*i)) n j) :
    Distance x n (i+j) := by
  rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
    show trace _ _ _=_ from g,show trace _ _ _=_ from a,Nat.add_comm i,append_train]

theorem shift (d : Bool) (s : Tape) (i : Nat) :
    fillTrace (stack i) (load d s)=load d (fillTrace (stack i) s) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [stack,Twin.train,fill_append,←show stack i=Twin.train history [] i from rfl,ih]
    have g := Repeat.packed history (load d (fillTrace history (fillTrace (stack i) s)))
    rw [passive,Repeat.unpacked] at g
    exact g

theorem leading (hn : 2≤n) (h : Running x n i c) (p : drop x n=block sub d s) :
    Distance x (n+14) (i+1) ∧ Mark (steps x (12*(i+1))) (n+14) (tip c) := by
  rw [block] at p
  have t := Repeat.before x n (12*i)
  rw [show trace _ _ _=stack i from h.pulses,p,shiftStock] at t
  obtain ⟨q,u⟩ := packet (front c) hn h.mark t
  rw [Nat.mul_add]
  exact ⟨join (Field.across h.pulses t) q,u⟩

theorem core (hn : 2≤n) (a : Distance x n i) (h : Mark (steps x (12*i)) n (tip c))
    (p : drop x n=load d s) :
    Distance x (n+34) (i+2) ∧ Mark (steps x (12*(i+2))) (n+34) (endWord d c) := by
  have t := Repeat.before x n (12*i)
  rw [show trace _ _ _=stack i from a,p,shift,load] at t
  obtain ⟨w,_⟩ := Stage.unpack t
  obtain ⟨q,u⟩ := head (d:=d) hn h w
  have e := (locked d).periods w i (by rw [At,train_size];exact a)
  rw [At,train_size] at e
  rw [Nat.mul_add]
  exact ⟨join e q,u⟩

theorem back (hn : 2≤n) (a : Distance x n i) (h : Mark (steps x (12*i)) n (endWord d c))
    (p : drop x n=prefixTape (finish sub) s) :
    Running x (n+288) (i+gain sub d c) (c ^^ d) := by
  have t := Repeat.before x n (12*i)
  rw [show trace _ _ _=stack i from a,p,shiftStock] at t
  obtain ⟨q,u⟩ := packet (follow sub d c) hn h t
  rw [←span sub]
  refine ⟨join (Field.across a t) q,?_⟩
  rw [Nat.mul_add,steps_add]
  exact u

theorem arrive (hn : 2≤n) (h : Running x n i c) (p : drop x n=block sub d s) :
    Running x (n+336) (i+(3+gain sub d c)) (c ^^ d) := by
  have t : drop x (n+14)=load d (prefixTape (finish sub) s) := Field.endStock p
  have r : drop x (n+14+34)=prefixTape (finish sub) s := by
    rw [Rec.split,t,load,Rec.tail]
  obtain ⟨a,b⟩ := leading hn h p
  obtain ⟨e,g⟩ := core (by omega) a b t
  rw [show i+(3+gain sub d c)=i+1+2+gain sub d c by omega]
  exact back (by omega) e g r

end Field.Write.Tally

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
