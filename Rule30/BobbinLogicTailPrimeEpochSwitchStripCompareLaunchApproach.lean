import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareLaunchInputs

/-! The two distant bits cross a blank region with a known parity
change. The final eleven sites at contact encode all three inputs. -/
namespace Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch

private theorem small (s : Bool) (j : Nat) : pulse s j<2^9 := by
  induction j with
  | zero => cases s <;> decide
  | succ j ih =>
    have p : pulse s (j+1)=Marker.grow (pulse s j) 1 := rfl
    rw [p]
    have h : ∀u : Fin 512,Marker.grow u.val 1<2^9 := by decide +kernel
    exact h ⟨pulse s j,ih⟩

private theorem blank (s d b : Bool) (n t : Nat) (l : t<gap n) (j : Int)
    (h : moving n t+1≤j) (r : j≤moving n t+2) :
    Rule30.run (row s d b n) (35+t) j=false := by
  rw [cone (untouched s d b n) _ j (by unfold moving at h;omega)]
  let k := (-2-↑t-j : Int).toNat
  have f := congrFun (advance s t) k
  unfold gap at l
  unfold moving selectorAt at h r
  rw [observation,Marker.slice,show (33:Int)-↑(35+t:Nat)-↑k=j by unfold k;omega] at f
  rw [f]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small s t)
    (Nat.pow_le_pow_right (by decide) (by unfold k;omega)))

def target (d b : Bool) (t : Nat) := if t%2=0 then b ^^ d else b

private theorem stepTarget (d b : Bool) (t : Nat) :
    (target d b t ^^ d)=target d b (t+1) := by
  unfold target
  by_cases h : t%2=0
  · rw [if_pos h,if_neg (by omega)]
    cases b <;> cases d <;> rfl
  rw [if_neg h,if_pos (by omega)]

theorem flying (s d b : Bool) (n t : Nat) (l : t≤gap n) :
    let x := Rule30.run (row s d b n) (35+t)
    x (moving n t-1)=target d b t ∧ x (moving n t)=d := by
  induction t with
  | zero => exact launch s d b n
  | succ t ih =>
    obtain ⟨p,q⟩ := ih (by omega)
    let x := Rule30.run (row s d b n) (35+t)
    let z := moving n t
    have a : x (z+1)=false := blank s d b n t l _ (by omega) (by omega)
    have g : x (z+2)=false := blank s d b n t l _ (by omega) (by omega)
    rw [show moving n (t+1)=z+1 by unfold z moving;omega]
    change Rule30.step x (z+1-1)=_ ∧ Rule30.step x (z+1)=_
    change x (z-1)=_ at p
    change x z=_ at q
    rw [show z+1-1=z by omega,Rule30.step,Rule30.step,show z+1-1=z by omega,
      show z+1+1=z+2 by omega,p,q,a,g,localRule,localRule,Bool.or_false,
      stepTarget,Bool.or_false,Bool.xor_false]
    exact ⟨rfl,rfl⟩

def approach (s d b : Bool) : Nat :=
  76 + (if s then 1024 else 0) + (if d then 2 else 0) + (if b ^^ d then 1 else 0)

private theorem table : ∀s d b : Bool, ∀j : Fin 11,
    (approach s d b).testBit j.val=
      if j.val=0 then b ^^ d else if j.val=1 then d else
        (if s then 401 else 400 : Nat).testBit (10-j.val) := by decide +kernel

theorem contact (s d b : Bool) (n : Nat) :
    Packet.Has (Rule30.run (row s d b n) (35+gap n)) (moving n (gap n)-1) 11
      (approach s d b) := by
  intro j l
  have h := table s d b ⟨j,l⟩
  dsimp only at h
  rw [h]
  by_cases f : j=0
  · have g := (flying s d b n (gap n) (Nat.le_refl _)).1
    rw [target,if_pos (by unfold gap;omega)] at g
    rw [if_pos f,show moving n (gap n)-1+↑j=moving n (gap n)-1 by omega,g]
  rw [if_neg f]
  by_cases q : j=1
  · rw [if_pos q,show moving n (gap n)-1+↑j=moving n (gap n) by omega,
      (flying s d b n (gap n) (Nat.le_refl _)).2]
  rw [if_neg q,cone (untouched s d b n) _ _ (by unfold moving;omega)]
  have g := fixed s (17+3*n)
  rw [show 4*(17+3*n)=gap n by unfold gap;omega] at g
  rw [←g,observation,Marker.slice,
    show (33:Int)-↑(35+gap n:Nat)-↑(10-j:Nat)=moving n (gap n)-1+↑j
      by unfold moving selectorAt gap;omega]

end Rule30.WriteChain.Strip.Head.Train.Compare.Timer.Launch
