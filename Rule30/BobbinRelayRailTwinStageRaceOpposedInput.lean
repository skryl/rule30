import Rule30.BobbinRelayRailTwinStageRaceOpposedRun

/-!
Prepare finite eastern prefixes with both fronts present, using a
uniform number of inverse scans of a two-ended reference row. The
western instruction starts directly in the initial row and never
uses an inverse observation schedule.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


def retime (x : Tape) (n r : Nat) (s : Tape) :=
  Rec.concat (passes x (15*r+2)) n (supply s)

variable {x y s : Tape} {i j k n r : Nat} {a : Bool}

theorem transport (hn : 2≤n) (e : ∀t<n,x t=y t) (h : Joint x n i j a) : Joint y n i j a := by
  have q (u d : Nat) : trace (steps y u) n d=trace (steps x u) n d :=
    (Profile.launch (x:=steps y u) (y:=steps x u)
      (fun i h => (through e u i h).symm) d).trans
      (Profile.launch (x:=steps x u) (y:=steps x u) (n:=n) (fun _ _ => rfl) d).symm
  have m := Guard.agree hn h.marker (through e _)
  refine ⟨?_,⟨(q _ _).trans h.ahead.1,?_⟩,m⟩
  · exact (q 0 _).trans h.rear
  cases a <;> exact (future_cons.mp m).1

theorem move (h : Pair x n (Turn.lead a) Turn.endMark i j) (l : r≤j) :
    Joint (passes x (15*r)) n (i+r) (j-r) a := by
  have split (r d : Nat) :
      train pulse Turn.endMark (r+d)=train pulse [] r ++ train pulse Turn.endMark d := by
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
  refine ⟨t,⟨?_,?_⟩,?_⟩
  · rw [time,Nat.mul_add,Profile.join,reverse_cancel,(AndWave.exactFront h.forward).1,
      u,append_train]
  · rw [time]
    exact (AndWave.exactFront h.forward).2
  rw [time]
  exact h.forward.mark

theorem prepared (hn : 2≤n) (h : Pair x n (Turn.lead a) Turn.endMark i j)
    (l : r≤j) (s : Tape) :
    Joint (steps (retime x n r s) 2) n (i+r) (j-r) a := by
  have e : ∀t<n,retime x n r s t=passes x (15*r+2) t := fun _ ht => if_pos ht
  have a : steps (passes x (15*r+2)) 2=passes x (15*r) :=
    by rw [passes_add,cancel]
  apply transport (x:=passes x (15*r)) hn _ (move h l)
  intro t ht
  exact ((through e 2 t ht).trans (congrFun a t)).symm

theorem controller (hn : 2≤n) (h : Pair x n (Turn.lead a) Turn.endMark i j)
    (l : r≤j) (p : 3≤i+r) (s : Tape) :
    Primed (steps (retime x n r s) 512) (n+713) pulse (15*value (i+r) (j-r) a)
      (Turn.lead (tag (j-r) a)) ∧
    drop (steps (retime x n r s) 512) (n+713)=s :=
  transfer hn p (prepared hn h l s) (Rec.tail _ _ _)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed
