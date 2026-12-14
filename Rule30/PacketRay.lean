import Rule30.PacketPreparation

/-!
The physical left half-row and the diagonal tape are in bijection.
One step back through the diagonal transducer, followed by dropping
the first digit, reconstructs the next pair of sites on the left.
-/
namespace Rule30.Diagonal.Packets
open Sections (drop)

def inward (u : Tape) := drop (undo u) 1

def recover (u : Tape) : Nat → Tape
  | 0 => u
  | k+1 => inward (recover u k)

/-- The k-th pair in the inverse construction, with k increasing
to the left, nearest pair first. -/
def basePair (u : Tape) (k : Nat) := recover u k 0

def realize (u : Tape) : Row := fun i =>
  if 0 < i then false else
  let j := (-i).toNat
  let d := basePair u (j/2)
  if j%2=0 then d.2 else d.1

theorem realized_blank (u : Tape) : Blank (realize u) := by
  intro i hi
  exact if_pos hi

private theorem step_back (u : Tape) (i : Nat) :
    send (inward u i) (u i) = u (i+1) := by
  have eq := inverse u
  unfold inward drop
  rw [Nat.add_comm 1]
  have h := congrFun eq.2 (i+1)
  rwa [turn,eq.2] at h

private theorem realize_pair (u : Tape) (k : Nat) :
    (realize u (-2*k-1), realize u (-2*k)) = basePair u k := by
  unfold realize
  rw [if_neg (show ¬ 0 < -2*(k:Int)-1 by omega),if_neg (show ¬ 0 < -2*(k:Int) by omega)]
  dsimp only
  rw [if_neg (by omega),if_pos (by omega),
      show (-(-2*(k:Int)-1)).toNat/2=k by omega,show (-(-2*(k:Int))).toNat/2=k by omega]

theorem read_realize (u : Tape) (k t : Nat) :
    readAt (realize u) (-2*k) t = recover u k t := by
  induction t generalizing k with
  | zero =>
    simpa only [readAt,run,Int.natCast_zero,Int.sub_zero,basePair] using realize_pair u k
  | succ t ih =>
    have e := step_back (recover u k) t
    rw [← e]
    change _ = send (recover u (k+1) t) (recover u k t)
    rw [← ih,← ih,readAt,readAt,readAt,run]
    dsimp only [Rule30.step,send]
    congr 3 <;> omega

theorem realize_all (u : Tape) : pairAt (realize u) 0 = u := by
  funext i
  have h := tailAt (realize u) 0 0 i
  rw [Nat.zero_add] at h
  exact h.trans (read_realize u 0 i)

private theorem inward_read (r : Row) (a : Int) :
    inward (readAt r a) = readAt r (a-2) := by
  funext i
  rw [inward,drop,Nat.add_comm 1,undo,readAt,readAt,readAt,run]
  dsimp only [Rule30.step,takeBack]
  rw [show a-↑(i+1:Nat)-1-1=a-2-i-1 by omega,
      show a-↑(i+1:Nat)-1=a-2-i by omega,
      show a-2-i+1=a-i-1 by omega,
      show a-↑(i+1:Nat)=a-i-1 by omega,
      show a-i-1+1=a-i by omega]
  simp [localRule,Bool.xor_assoc]

theorem recover_read (r : Row) (a : Int) (k : Nat) :
    recover (readAt r a) k = readAt r (a-2*k) := by
  induction k with
  | zero => simp [recover]
  | succ k ih =>
    rw [recover,ih,inward_read,show a-2*k-2=a-2*↑(k+1:Nat) by omega]

theorem read_equal {r q : Row} {a b : Int} (h : readAt r a = readAt q b)
    (i : Int) (hi : i ≤ a) : r i = q (i-a+b) := by
  let k := (a-i).toNat/2
  have e := congrArg (fun u => recover u k 0) h
  dsimp only at e
  rw [recover_read,recover_read] at e
  simp only [readAt,run,Int.natCast_zero,Int.sub_zero,Prod.mk.injEq] at e
  by_cases l : i=a-2*k-1
  · rw [show i-a+b=b-2*k-1 by omega,l];exact e.1
  · have u : i=a-2*k := by unfold k at *;omega
    rw [show i-a+b=b-2*k by omega,u];exact e.2

theorem read_injective {r q : Row} {a : Int} (h : readAt r a = readAt q a)
    (i : Int) (hi : i ≤ a) : r i = q i := by
  simpa using read_equal h i hi

end Rule30.Diagonal.Packets
