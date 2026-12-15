import Rule30.TwoFiveMeter

/-!
One fixed left exterior and an arbitrary right input. The orbit
itself generates the data seen by the gate. For any chosen number
of checks we may substitute a finite controller on the left without
changing the right subsystem through that check.
-/
namespace Rule30.Two.Feedback.Five.Meter
open Packet Plan.Packed Routing.Op

private def ring : Nat := 0x4a43cbe710b5bcb4841f4627477be47839b9
def profile : Row := fun i =>
  if i< -7 then ring.testBit ((i+7)%143).toNat else (42:Nat).testBit (i+7).toNat

theorem periodic (i : Int) (h : i< -7) : profile (i-143)=profile i := by
  rw [profile,profile,if_pos (by omega),if_pos h,show (i-143+7)%143=(i+7)%143 by omega]

private def sample := join 1 22 (ring >>> 121) (join 1 143 ring 42)

private theorem window : Has profile (-172) 183 sample := by
  have a : Has profile (-172) 22 (ring >>> 121) := by
    intro i hi
    rw [Nat.testBit_shiftRight,profile,if_pos (by omega),
      show ((-172+(i:Int)+7)%143).toNat=121+i by omega]
  have b : Has profile (-150) 143 ring := by
    intro i hi
    rw [profile,if_pos (by omega),show ((-150+(i:Int)+7)%143).toNat=i by omega]
  have c : Has profile (-7) 18 42 := by
    intro i hi
    rw [profile,if_neg (by omega),show (-7+(i:Int)+7).toNat=i by omega]
  exact a.append (b.append c)

private theorem present : cmd.Present profile := by
  intro i hi
  change i<11 at hi
  change Nat.testBit 681 i=profile (-11+i)
  have a : ∀ i : Fin 11, Nat.testBit 681 i.val=sample.testBit (161+i.val) := by decide +kernel
  rw [a ⟨i,hi⟩,window _ (by omega)]
  congr 1
  dsimp;omega

private theorem cycle (i : Int) (hi : i<0) : run profile 11 i=profile i := by
  by_cases h : -161≤i
  · have g := (window.after (m:=161) 11 (by decide)).replace (m:=161)
      (by decide) (b:=sample >>> 11) (by decide +kernel)
    have e := (g (i+161).toNat (by omega)).symm
    rw [Nat.testBit_shiftRight,window _ (by omega),show -172+↑(11:Nat)+↑(i+161).toNat=i by omega,
      show -172+↑(11+(i+161).toNat)=i by omega] at e
    exact e
  have a : run profile 11 i=run profile 11 (i+143) := by
    rw [show i=i+143-143 by omega,← Recurrent.translate,
      show i+143-143+143=i+143 by omega]
    apply light_cone
    intro j _ hj
    exact periodic j (by omega)
  have q := periodic (i+143) (by omega)
  rw [show i+143-143=i by omega] at q
  exact a.trans ((cycle (i+143) (by omega)).trans q.symm)
termination_by (-i).toNat
decreasing_by omega

theorem fixed : LeftEq profile (cmd.load profile) := by
  intro i hi
  have p := ready safe profile
  refine recover safe present p.1 (n:=(-i).toNat) ?_ i (by omega) hi
  intro j _ hj
  rw [p.2 j hj]
  change run profile 11 (j+11-11)=profile j
  rw [show j+11-11=j by omega]
  exact cycle j hj

def Same (x y : Row) := ∀ i, 0≤i → x i=y i

theorem read {x y r : Row} (a : LeftEq x (cmd.load y)) (e : Same x r) :
    Same (run x 11) (step r) := by
  have p : Has x (-11) 11 681 := (readied safe a).1
  have q : Has (cmd.load (fun _ => false)) (-11) 11 681 := (ready safe _).1
  intro i hi
  apply light_cone
  intro j lo _
  unfold attach
  split
  · have c := (p (j+11).toNat (by omega)).symm.trans (q _ (by omega))
    rwa [show -11+↑(j+11).toNat=j by omega] at c
  exact e _ (by omega)

theorem recurrence (x : Row) (n : Nat) :
    series (n+1) x 0=((!series n x 0) && sense (series n x)) := by
  let v := series n x
  let y := attach (cmd.load (fun _ => false)) v
  have h : LeftEq y (cmd.load (fun _ => false)) := fun _ hi => if_pos hi
  have a := (one h).2
  have b : y 0=v 0 := if_neg (by decide : ¬(0:Int)<0)
  have f : sense y=sense v := by
    have t : (fun i : Nat => y (1+i))=(fun i : Nat => v (1+i)) := by
      funext i
      exact if_neg (by omega : ¬(1:Int)+↑i<0)
    unfold sense field
    rw [t]
  rw [b,f] at a
  exact a

theorem repeat_first (r : Row) (n : Nat) : series (n+1) r=series n (step r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [series,ih];rfl

theorem initial {x r : Row} (a : LeftEq x profile) (e : Same x r) (n : Nat) :
    LeftEq (run x (11*n)) profile ∧ Same (run x (11*n)) (series n r) := by
  induction n with
  | zero => exact ⟨a,e⟩
  | succ n ih =>
    have q := ih.1.trans fixed
    rw [Nat.mul_succ,run_add,series]
    exact ⟨(one q).1,read q ih.2⟩

theorem through {x y r : Row} {n : Nat} (a : LeftEq x (load n y)) (e : Same x r) :
    LeftEq (run x (11*n)) y ∧ Same (run x (11*n)) (series n r) := by
  induction n generalizing x r with
  | zero => exact ⟨a,e⟩
  | succ n ih =>
    rw [load] at a
    rw [Nat.mul_succ,Nat.add_comm,run_add,repeat_first]
    exact ih (one a).1 (read a e)

end Rule30.Two.Feedback.Five.Meter
