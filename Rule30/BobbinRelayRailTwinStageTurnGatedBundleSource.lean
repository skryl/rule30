import Rule30.BobbinRelayRailTwinStageTurnGatedBundlePrime

/-!
Add two unmodified return records to the encoder. The known rear
marker can now be propagated through a two-ended arithmetic gate.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

structure Input (x : Tape) (n i j : Nat) (a : Bool) (s : Tape) : Prop
    extends Double.Loaded x n i j a s where
  extended : At (steps x 28) n (train pulse long j)

def source (a b : Bool) (k m : Nat) := steps
  (Turn.initial a b k (Turn.supply m
    (Turn.supply 2 (Rec.concat Double.stem.testBit 130 (fun _ => false))))) 13

def depthAt (k m : Nat) := last k m+1+6986
def tape (a b : Bool) (k m r : Nat) (s : Tape) :=
  Double.prepare (source a b k m) (depthAt k m) (r+60) s

variable {x s : Tape} {n i j k m r : Nat} {a b : Bool}

theorem rewind {u : Trace} (h : At x n (train pulse u j)) (l : r≤j) (s : Tape) :
    At (steps (Double.prepare x n r s) 28) n (train pulse u (j-r)) := by
  have split (r d : Nat) :
      train pulse u (r+d)=train pulse [] r ++ train pulse u d := by
    induction r with
    | zero => simp [train]
    | succ r ih => rw [Nat.succ_add,train,train,ih,List.append_assoc]
  rw [←Nat.add_sub_of_le l,split] at h
  have t := (At.take h).2
  rw [train_len,show pulse.length=15 by rfl,List.length_nil,Nat.add_zero] at t
  have e : ∀k<n,Double.prepare x n r s k=passes x (15*r+28) k :=
    fun _ hk => if_pos (by omega)
  have z : steps (passes x (15*r+28)) 28=passes x (15*r) := by rw [passes_add,cancel]
  have g : ∀k<n,steps (Double.prepare x n r s) 28 k=passes x (15*r) k :=
    fun k hk => (through e 28 k hk).trans (congrFun z k)
  exact ((Profile.launch g (train pulse u (j-r)).length).trans (Profile.launch (x:=passes x (15*r))
    (y:=passes x (15*r)) (n:=n) (fun _ _ => rfl) (train pulse u (j-r)).length).symm).trans t

theorem prepared (a b : Bool) (k m r : Nat) (l : r≤Turn.back b k m) (s : Tape) :
    Input (tape a b k m r s) (depthAt k m) (Turn.front a k m+r+(2*Turn.speed a+60))
      (Turn.back b k m-r) a s := by
  obtain ⟨p,d⟩ := Turn.execute a b k m
    (Turn.supply 2 (Rec.concat Double.stem.testBit 130 (fun _ => false)))
  unfold Turn.Result at p
  obtain ⟨u,d⟩ := Stage.unpack d
  obtain ⟨v,d⟩ := Stage.unpack d
  have t := (Stage.unpack d).1
  have q := Turn.next (by unfold last;omega) p u
  have g := Turn.next (by unfold last;omega) q v
  have e := extended (primed p.backward u) v
  have h : r+60≤Turn.back b k m+30+30 := by omega
  have y := Double.prepared (by unfold last;omega) g h t s
  have z := rewind e h s
  rw [show Turn.front a k m+r+(2*Turn.speed a+60)=
        Turn.front a k m+Turn.speed a+Turn.speed a+(r+60) by omega,
      show Turn.back b k m-r=Turn.back b k m+30+30-(r+60) by omega]
  exact ⟨y,z⟩

def bias (N : Nat) := Double.Exact.bias N+378
def sizeAt (N i j : Nat) := depthAt (Double.Exact.pre i j) (Double.Exact.post N i j)
def exactTape (N i j : Nat) (s : Tape) := tape false true
  (Double.Exact.pre i j) (Double.Exact.post N i j) (Double.Exact.phase N i j) s

theorem square {N : Nat} (u : i≤N) (v : j≤N) (s : Tape) :
    Input (exactTape N i j s) (sizeAt N i j) (bias N+i) j false s := by
  have e : Turn.front false (Double.Exact.pre i j) (Double.Exact.post N i j)+
      Double.Exact.phase N i j+(2*Turn.speed false+60)=bias N+i := by
    simp [Turn.front,Turn.speed,bias,Double.Exact.pre,Double.Exact.post,
      Double.Exact.phase,Double.Exact.bias]
    omega
  have q : Turn.back true (Double.Exact.pre i j) (Double.Exact.post N i j)=
      Double.Exact.phase N i j+j := by
    simp [Turn.back,Stage.rate,Double.Exact.pre,Double.Exact.post,Double.Exact.phase]
    omega
  have h := prepared false true (Double.Exact.pre i j) (Double.Exact.post N i j)
    (Double.Exact.phase N i j) (by rw [q];omega) s
  rw [e,q,Nat.add_sub_cancel_left] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle
