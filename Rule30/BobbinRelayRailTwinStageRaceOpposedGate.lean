import Rule30.BobbinRelayRailTwinStageRaceOpposedSource

/-!
The rear test writes one cell at tick two. This is the complete
control input. Every bit to its west is independent of the result.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 16000


def word (v : Bool) := minusBits ^^^ (!v).toNat
def arm (v : Bool) (s : Tape) := Guard.pad (word v) 713 34 s
def trains := train pulse [] 34

theorem launchLow :
    examine 711 (word false) [] (train pulse [] 3).reverse
      (trains.reverse ++ Turn.lead true)=true := by decide +kernel

theorem wordAt (v : Bool) : (word v).testBit 0=v := by cases v <;> rfl

theorem same (b c : Bool) (s : Tape) (i : Nat) (p : 0<i) :
    arm b s i=arm c s i := by
  unfold arm Guard.pad
  rw [Rec.concat,Rec.concat]
  split
  · have q (b : Bool) : (!b).toNat.testBit i=false := by
      cases b
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1<2^1)
          (Nat.pow_le_pow_right (by decide) p))
      simp
    rw [word,word,Nat.testBit_xor,Nat.testBit_xor,q,q]
  rfl

theorem powered (s : Tape) : fill cold (plate s)=arm true s := by
  rw [←ready,Repeat.unscan,Repeat.unscan,Repeat.fillSend]
  rfl

theorem off (s : Tape) : fill hot (plate s)=arm false s := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    rw [same false true s _ (by omega),←powered]
    cases i <;> rfl

variable {x s : Tape} {n i j : Nat} {a : Bool}

theorem port (h : Joint (steps x 2) n i j a) (d : drop x n=supply s) :
    drop (steps x 2) n=arm (j != 0) s := by
  have e := Repeat.before (push x) n 1
  change drop (steps x 2) n=fill (state (push (push x)) n) (drop (push x) n) at e
  rw [e,(rear h).2,release h d]
  cases j
  · exact off s
  · exact powered s

theorem written (h : Joint (steps x 2) n i j a) (d : drop x n=supply s) :
    steps x 2 n=(j != 0) ∧ drop (steps x 2) (n+1)=drop (arm true s) 1 := by
  exact ⟨(congrFun (port h d) 0).trans (wordAt _),
    by rw [Rec.split,port h d];exact funext fun i => same _ _ _ _ (by omega)⟩

theorem setPort (h : Joint (steps x 2) n i j a) (d : drop x n=supply s) (v : Bool) :
    drop (replace (steps x 2) n v) n=arm v s := by
  funext j
  change replace _ _ _ (n+j)=_
  cases j with
  | zero =>
    rw [Nat.add_zero,replace,if_pos rfl,arm,Guard.pad,Rec.concat,
      if_pos (by decide),wordAt]
  | succ k =>
    rw [replace,if_neg (by omega)]
    exact (congrFun (port h d) (k+1)).trans (same _ _ _ _ (by omega))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed
