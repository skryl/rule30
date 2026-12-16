import Rule30.DoubleRelayKillPinRingEdit

/-!
Each of the two earlier generated digits can independently
change the subsequent high bit of the command. The intervention
also preserves the intermediate older data and controls all
future alarm occurrences.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Ring
set_option Elab.async false

def revise (s : Supply) (d : Bool) (h : Test) (b : Bool) :=
  edit (row s d h both) (slot b) 663 (-301)
def flipped (s : Supply) (d : Bool) (h : Test) (b : Bool) :=
  flip (run (row s d h both) (written (slot b)))

variable (s : Supply) (d : Bool) (h : Test) (b : Bool)

theorem moved : Job.Join (schedule s d h) (state s d h (removed b)) (slot b) 663
    (flipped s d h b) := by
  have t := early s d h both 0 (slot b) (by unfold slot;split <;> omega)
    (by unfold slot turns;split <;> omega)
  rw [index,Nat.mul_zero,Nat.zero_add] at t
  obtain ⟨a,c⟩ := positioned s (choice d h) b
  rw [tag,a] at t
  have u := t.switch.advance
  rw [show (!true)=false by rfl,←c] at u
  exact u

theorem current (n : Nat) (l : slot b<n) :
    Job.Ready (schedule s d h) n (revise s d h b (7807*n))
      (state s d h (removed b) n) := by
  have e := (moved s d h b).later (path _ _ _ _) (by decide) (n-(slot b+1))
  rw [Nat.add_sub_of_le l,show 7807*(n-(slot b+1)+1)-663=7807*n-(7807*slot b+663) by omega] at e
  rw [revise,edit,Job.adjustRow,if_neg (by omega)]
  exact e

theorem continued (n t : Nat) (l : slot b<n) :
    revise s d h b (7807*n+t)=run (revise s d h b (7807*n)) t := by
  rw [revise,edit,Job.adjustRow,if_neg (by omega),Job.adjustRow,if_neg (by omega),←run_add,
    show 7807*n+t-(7807*slot b+663)=7807*n-(7807*slot b+663)+t by omega]

theorem carried (n : Nat) (l : slot b≤n) :
    revise s d h b (packet n) (-403)=raw (row s d h (removed b)) n := by
  have e := (moved s d h b).packet (path _ _ _ _) (by decide) (n-slot b)
  rw [Nat.add_sub_of_le l,
    show 7807*(n-slot b)+884-663=packet n-(7807*slot b+663) by unfold packet;omega] at e
  have f := (e.data 7 (by decide)).symm.trans ((arrived s d h (removed b) n).data 7 (by decide))
  rw [revise,edit,Job.adjustRow,if_neg (by unfold packet;omega)]
  rw [shift,shift,show (0:Int)+↑(7:Nat)+ -410= -403 by decide] at f
  exact f

theorem preserved (j : Nat) (l : j<s.later.length) :
    let x := revise s d h b
    let n := cross s 0 j
    (x (packet (n 0)) (-403) ^^ x (packet (n 1)) (-403))=bit s.initial j := by
  have u (i : Nat) := carried s d h b (cross s 0 j i)
    (by unfold slot cross index;split <;> omega)
  have e : Renew.spin (tag d h) (removed b) 0=some (removed b) := rfl
  obtain ⟨a,c,_⟩ := crossed s e j l
  dsimp only
  rw [u,u,a,c,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor];rfl

theorem control :
    let x := row s d h both
    let y := revise s d h b
    let n := finished s 0
    run x (spot n) (-303)=h both ∧ y (spot n) (-303)=h (removed b) ∧
      run x (write n) (-321)=choice d h both ∧ y (write n) (-321)=choice d h (removed b) ∧
      Rule30.Packet.Has (y (write n)) (-339) 19 (Rewrite.code (choice d h (removed b))) := by
  have a : Renew.spin (tag d h) both 0=some both := rfl
  have c : Renew.spin (tag d h) (removed b) 0=some (removed b) := rfl
  have l : slot b<finished s 0 := by unfold slot finished index turns;split <;> omega
  obtain ⟨f,g⟩ := available s c (current s d h b _ l)
  have t := Meet.transmit f
  rw [g,show (stage s d h 0).gap=9 by rfl] at t
  have r : (stage s d h 0).second.Trace (revise s d h b (write (finished s 0)))
      (rest s d h 0) (choice d h (removed b)) := by
    rw [write,continued _ _ _ _ _ _ l]
    rw [←run_add] at t
    exact t
  dsimp only
  refine ⟨(contact s a).2,?_,?_,?_,(coded s r).1⟩
  · rw [spot,continued _ _ _ _ _ _ l];exact g
  · have u := (word s a).pin
    rw [Rewrite.Pass.site,show (stage s d h 0).second.distance=318 by rfl,
      show (-3:Int)-↑(318:Nat)= -321 by decide] at u
    exact u
  have u := r.pin
  rw [Rewrite.Pass.site,show (stage s d h 0).second.distance=318 by rfl,
    show (-3:Int)-↑(318:Nat)= -321 by decide] at u
  exact u

theorem nandChange :
    let x := row s false nand both
    let y := revise s false nand b
    let n := finished s 0
    run x (spot n) (-303)=false ∧ y (spot n) (-303)=true ∧
      run x (write n) (-321)=false ∧ y (write n) (-321)=true ∧
      Rule30.Packet.Has (y (write n)) (-339) 19 385315 := by
  cases b <;> exact control _ _ _ _

theorem nandHalt (z : Bits) :
    alarm.eventually (row s false nand z) ↔ z=both := by
  rw [alarm,halts,plain,KillPin.nandHalt]

theorem nandNormal (z : Bits) (t : Nat) :
    alarm.fires (run (row s false nand z) t) ↔
      ∃ i,t=seen i ∧ z=both ∧ turns s.later≤i := by
  rw [alarm,detector]
  apply exists_congr
  intro i
  rw [plain,criterion]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  constructor
  · intro l
    by_cases u : i<turns s.later
    · rw [Nat.div_eq_of_lt u] at l;omega
    omega
  exact fun l => Nat.div_pos l (positive _)

theorem suppress (t : Nat) : ¬alarm.fires (revise s false nand b t) := by
  intro a
  obtain ⟨i,_,f⟩ := (reports both (moved s false nand b) (by decide) t).mp a
  split at f
  · rename_i l
    rw [Nat.div_eq_of_lt (by unfold slot at l;unfold turns;split at l <;> omega)] at f
    contradiction
  rw [plain,criterion] at f
  exact (show removed b≠both by cases b <;> decide) f.1

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Ring
