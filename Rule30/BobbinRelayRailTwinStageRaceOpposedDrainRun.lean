import Rule30.BobbinRelayRailTwinStageRaceOpposedDrainFront
import Rule30.BobbinRelayRailTwinStageRaceOpposedDrainFull

/-!
The inverse reference moves three pulses per record. While J is
positive this sends (I,J) to (I+15,J-1). The western material is
one fixed 268-ray word repeated indefinitely. Physical observation
of the inverse reference uses exponential dates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Drain
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


structure Loaded (x : Tape) (n i j : Nat) (a : Bool) : Prop where
  rear : At x n (train pulse endMark j)
  ahead : Ahead x n i
  marker : Future (steps x (15*i)) n (Turn.lead a)

variable {x s : Tape} {n i j r : Nat} {a : Bool}

theorem trimRear (g : At x n (train pulse Turn.endMark j)) :
    At x n (train pulse endMark j) := by
  induction j generalizing x with
  | zero => exact (At.take (a:=endMark) (b:=Turn.endMark.drop 9) g).1
  | succ j ih =>
    obtain ⟨u,v⟩ := At.take (a:=pulse) (b:=train pulse Turn.endMark j) g
    exact u.extend (ih v)

theorem init (h : Joint x n i j a) : Loaded x n i j a :=
  ⟨trimRear h.rear,h.ahead,h.marker⟩

theorem primed (h : Loaded x n i (j+1) a) :
    Primed x n pulse (15*i) (Turn.lead a) := by
  have u := (At.take (a:=pulse) (b:=train pulse endMark j) h.rear).1
  refine ⟨rfl,(At.take (a:=pulse.take 4) (b:=pulse.drop 4) u).1,?_,h.marker⟩
  unfold past part
  rw [show 15*i%15=0 by omega,show 15*i/15=i by omega]
  exact h.ahead.1

theorem copies : base=Rec.concat bits.testBit 268 base :=
  (Stage.fixed (l:=268) bits.testBit 1).symm

theorem stable : Repeat.unscan pulse base=base := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [copies,Guard.Stable.preserve locked,Rec.concat,Rec.concat]
    split
    · rfl
    exact ih _ (by omega)

theorem loadBase : port true base=base := by
  rw [port,Guard.pad,Guard.Stable.repeatable stable]
  exact copies.symm

theorem normal (hn : 2≤n) (h : Loaded x n i (j+1) a) (d : drop x n=base) :
    Pair x (n+268) (Turn.lead false) endMark (i+12) (j+1+2) ∧
    drop x (n+268)=base := by
  obtain ⟨w,t⟩ := Stage.unpack (d.trans copies)
  exact ⟨⟨throughFront hn (primed h) w,throughFull h.rear w⟩,t⟩

theorem adjust (h : Pair x n (Turn.lead false) endMark i (j+3)) (d : drop x n=base) :
    Loaded (passes x 45) n (i+3) j false ∧ drop (passes x 45) n=base := by
  have e : train pulse endMark (j+3)=train pulse [] 3 ++ train pulse endMark j := by
    rw [Nat.add_comm j 3]
    generalize 3=r
    induction r with
    | zero => simp [train]
    | succ r ih => rw [Nat.succ_add,train,train,ih,List.append_assoc]
  have b := h.backward
  rw [e] at b
  obtain ⟨u,g⟩ := At.take b
  have len : (train pulse [] 3).length=45 := by rfl
  rw [len] at g
  rw [At,len] at u
  have time : steps (passes x 45) (15*(i+3))=steps x (15*i) := by
    rw [Nat.mul_add,Nat.add_comm (15*i),steps_add,cancel]
  refine ⟨⟨g,⟨?_,?_⟩,?_⟩,?_⟩
  · rw [time,Nat.mul_add,Profile.join,reverse_cancel,(AndWave.exactFront h.forward).1,
      u,append_train]
  · rw [time]
    exact (AndWave.exactFront h.forward).2
  · rw [time]
    exact h.forward.mark
  have q := Repeat.before (passes x 45) n 45
  rw [cancel,d,u] at q
  rw [←Repeat.unpacked (train pulse [] 3) (drop (passes x 45) n),←q,Guard.Stable.repeatable stable]

theorem step (hn : 2≤n) (h : Loaded x n i (j+1) a) (d : drop x n=base) :
    Loaded (passes x 45) (n+268) (i+15) j false ∧ drop (passes x 45) (n+268)=base := by
  obtain ⟨u,g⟩ := normal hn h d
  exact adjust u g

theorem run (hn : 2≤n) (h : Loaded x n i j a) (d : drop x n=base) (l : r≤j) :
    Loaded (passes x (45*r)) (n+268*r) (i+15*r) (j-r) ((r==0) && a) ∧
    drop (passes x (45*r)) (n+268*r)=base := by
  induction r with
  | zero => exact ⟨h,d⟩
  | succ r ih =>
    obtain ⟨u,g⟩ := ih (by omega)
    rw [show j-r=j-(r+1)+1 by omega] at u
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,passes_add,←Nat.add_assoc,
      ←Nat.add_assoc,show (r+1==0)=false by simp,Bool.false_and]
    exact step (by omega) u g

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Drain
