import Rule30.BobbinRelayRailTwinStageTurnGatedRearWire

/-!
Prepare both train ends and the stem by a finite inverse scan. The
western wire starts in a shared, fixed state for every operand. The
reference row describes initial data only. No scan updates the orbit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Rear
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 18000000

def prepare (x : Tape) (n r : Nat) (s : Tape) :=
  Rec.concat (passes x (15*r+24)) (n+91) (wire s)

structure Loaded (x : Tape) (n i j : Nat) (a : Bool) (s : Tape) : Prop where
  size : 2≤n
  ends : Ends (steps x 24) n i j a
  fixed : Window (steps x 24) n 91 stem.testBit
  supply : drop x (n+91)=wire s

variable {x y s : Tape} {i j k n r : Nat} {a : Bool}

theorem Ends.agree (h : Ends x n i j a) (e : ∀t<n,x t=y t) : Ends y n i j a := by
  have q (u d : Nat) : trace (steps y u) n d=trace (steps x u) n d :=
    (Profile.launch (x:=steps y u) (y:=steps x u)
      (fun t ht => (through e u t ht).symm) d).trans
      (Profile.launch (x:=steps x u) (y:=steps x u) (n:=n) (fun _ _ => rfl) d).symm
  have m : Future (steps y (15*i)) n (lead a) := by
    rw [Future,←steps_add,q,steps_add]
    exact h.next
  refine ⟨(q 0 _).trans h.back,⟨(q _ _).trans h.front.1,?_⟩,m⟩
  cases a <;> exact (future_cons.mp m).1

theorem rewind (h : Pair x n (lead a) endMark i j) (l : r≤j)
    (w : Window x n 91 stem.testBit) :
    Ends (passes x (15*r)) n (i+r) (j-r) a ∧ Window (passes x (15*r)) n 91 stem.testBit := by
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
  have steadyStem : Steady pulse (digits "102120202121212") stem 91 := by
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
    (l : r≤j) (w : Window x n 91 stem.testBit) (s : Tape) :
    Loaded (prepare x n r s) n (i+r) (j-r) a s := by
  obtain ⟨p,v⟩ := rewind h l w
  have e : ∀t<n+91,prepare x n r s t=passes x (15*r+24) t := fun _ ht => if_pos ht
  have z : steps (passes x (15*r+24)) 24=passes x (15*r) := by rw [passes_add,cancel]
  have u : ∀t<n+91,steps (prepare x n r s) 24 t=passes x (15*r) t :=
    fun t ht => (through e 24 t ht).trans (congrFun z t)
  exact ⟨hn,p.agree (fun t ht => (u _ (by omega)).symm),
    fun k hk => (u _ (by omega)).trans (v k hk),Rec.tail _ _ _⟩

def limit (k : Nat) := last k 0+1
def ref (a b : Bool) (k : Nat) := steps
  (Turn.initial a b k (Rec.concat stem.testBit 91 (fun _ => false))) 13

/-- The inverse phase depends on k alone. With this choice the front is
identical in both branches, while the rear carries either zero or k. -/
def pairInput (a b : Bool) (k : Nat) (s : Tape) :=
  prepare (ref a b k) (limit k) (22*k+10) s

theorem pairLoaded (a b : Bool) (k : Nat) (s : Tape) :
    Loaded (pairInput a b k s) (limit k) (154*k+67) (if b then k else 0) a s := by
  obtain ⟨p,t⟩ := Turn.start a b k (Rec.concat stem.testBit 91 (fun _ => false))
  have l : 22*k+10≤Stage.rate b*k+10 := by cases b <;> simp [Stage.rate] <;> omega
  have e := prepared (by unfold last;omega) p l (Stage.unpack t).1 s
  rw [show 132*k+57+(22*k+10)=154*k+67 by omega,
    show Stage.rate b*k+10-(22*k+10)=(if b then k else 0) by
      cases b <;> simp [Stage.rate] <;> omega] at e
  exact e

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Rear
