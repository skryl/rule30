import Rule30.BobbinRelayRailTwinStageTurnGatedDoubleWire

/-!
Uniform finite preparation for the second transfer. The phase is
constant over each square of operands. No test or branch result is
used to choose the wire or the commands.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def prepare (x : Tape) (n r : Nat) (s : Tape) :=
  Rec.concat (passes x (15*r+28)) (n+130) (wire s)

structure Loaded (x : Tape) (n i j : Nat) (a : Bool) (s : Tape) : Prop where
  size : 2≤n
  ends : Rear.Ends (steps x 28) n i j a
  fixed : Window (steps x 28) n 130 stem.testBit
  supply : drop x (n+130)=wire s

variable {x y s : Tape} {i j k n r : Nat} {a : Bool}

theorem rewind (h : Pair x n (lead a) endMark i j) (l : r≤j)
    (w : Window x n 130 stem.testBit) :
    Rear.Ends (passes x (15*r)) n (i+r) (j-r) a ∧ Window (passes x (15*r)) n 130 stem.testBit := by
  have split (r d : Nat) :
      train pulse endMark (r+d)=train pulse [] r ++ train pulse endMark d := by
    induction r with
    | zero => simp [train]
    | succ r ih => rw [Nat.succ_add,train,train,ih,List.append_assoc]
  have b := h.backward
  rw [←Nat.add_sub_of_le l,split] at b
  obtain ⟨u,t⟩ := At.take b
  have len : (train pulse [] r).length=15*r := by rw [train_len];rfl
  rw [len] at t
  rw [At,len] at u
  have time : steps (passes x (15*r)) (15*(i+r))=steps x (15*i) := by
    rw [Nat.mul_add,Nat.add_comm (15*i),steps_add,cancel]
  have steadyStem : Steady pulse (clock) stem 130 := by
    apply steady <;> decide +kernel
  refine ⟨⟨t,⟨?_,?_⟩,?_⟩,w.cycle u (fun k => steadyStem.still r k.val k.isLt)⟩
  · have p : past pulse (15*i)=train pulse [] i := by
      rw [past,part,show 15*i%15=0 by omega,show 15*i/15=i by omega];rfl
    rw [time,Nat.mul_add,Profile.join,reverse_cancel,h.forward.train,p,u,append_train]
  · rw [time]
    cases a <;> exact (future_cons.mp h.forward.mark).1
  rw [time]
  exact h.forward.mark

theorem prepared (hn : 2≤n) (h : Pair x n (lead a) endMark i j)
    (l : r≤j) (w : Window x n 130 stem.testBit) (s : Tape) :
    Loaded (prepare x n r s) n (i+r) (j-r) a s := by
  obtain ⟨p,v⟩ := rewind h l w
  have e : ∀t<n+130,prepare x n r s t=passes x (15*r+28) t := fun _ ht => if_pos ht
  have z : steps (passes x (15*r+28)) 28=passes x (15*r) := by rw [passes_add,cancel]
  have u : ∀t<n+130,steps (prepare x n r s) 28 t=passes x (15*r) t :=
    fun t ht => (through e 28 t ht).trans (congrFun z t)
  exact ⟨hn,p.agree (fun t ht => (u _ (by omega)).symm),
    fun k hk => (u _ (by omega)).trans (v k hk),Rec.tail _ _ _⟩

def limit (k : Nat) := last k 0+1
def ref (a b : Bool) (k : Nat) := steps
  (Turn.initial a b k (Rec.concat stem.testBit 130 (fun _ => false))) 13

/-- The inverse phase depends on k alone. With this choice the front is
identical in both branches, while the rear carries either zero or k. -/
def pairInput (a b : Bool) (k : Nat) (s : Tape) :=
  prepare (ref a b k) (limit k) (22*k+10) s

theorem pairLoaded (a b : Bool) (k : Nat) (s : Tape) :
    Loaded (pairInput a b k s) (limit k) (154*k+67) (if b then k else 0) a s := by
  obtain ⟨p,t⟩ := Turn.start a b k (Rec.concat stem.testBit 130 (fun _ => false))
  have l : 22*k+10≤Stage.rate b*k+10 := by cases b <;> simp [Stage.rate] <;> omega
  have e := prepared (by unfold last;omega) p l (Stage.unpack t).1 s
  rw [show 132*k+57+(22*k+10)=154*k+67 by omega,
    show Stage.rate b*k+10-(22*k+10)=(if b then k else 0) by
      cases b <;> simp [Stage.rate] <;> omega] at e
  exact e

def config (x : Tape) (n : Nat) : Row := fun z => RingScan.row x (z-↑(n+407 : Nat))

theorem translate (x : Tape) (n t : Nat) (p : Int) :
    Rule30.run (config x n) t p=Rule30.run (RingScan.row x) t (p-↑(n+407 : Nat)) := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,ih,ih,ih,
      show p-1-↑(n+407 : Nat)=p-↑(n+407 : Nat)-1 by omega,
      show p+1-↑(n+407 : Nat)=p-↑(n+407 : Nat)+1 by omega]

namespace Grid

open Rear.Grid

def reference (N i j : Nat) := steps
  (Turn.initial true false (pre N i j)
    (Turn.supply (post N i j) (Rec.concat stem.testBit 130 (fun _ => false)))) 13
def tape (N i j : Nat) (f : Program) :=
  prepare (reference N i j) (Rear.Grid.width N i j) (Rear.Grid.depth N) (stock f 0)
def initial (N i j : Nat) (f : Program) := config (tape N i j f) (Rear.Grid.width N i j)

variable {N i j k : Nat}

theorem square (u : i≤N) (v : j≤N) (f : Program) :
    Loaded (tape N i j f) (Rear.Grid.width N i j) (Rear.Grid.count N i) (110*j) true (stock f 0) := by
  have a : Turn.front true (pre N i j) (post N i j)+Rear.Grid.depth N=Rear.Grid.count N i := by
    simp [Turn.front,Turn.speed,pre,post,Rear.Grid.depth,Rear.Grid.count]
    omega
  have b : Turn.back false (pre N i j) (post N i j)=Rear.Grid.depth N+110*j := by
    simp [Turn.back,Stage.rate,pre,post,Rear.Grid.depth]
    omega
  obtain ⟨h,d⟩ := Turn.execute true false (pre N i j) (post N i j)
    (Rec.concat stem.testBit 130 (fun _ => false))
  unfold Result at h
  have p := prepared (by unfold last;omega) h (r:=Rear.Grid.depth N) (by rw [b];omega)
    (Stage.unpack d).1 (stock f 0)
  rw [a,b,Nat.add_sub_cancel_left] at p
  exact p

end Grid

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
