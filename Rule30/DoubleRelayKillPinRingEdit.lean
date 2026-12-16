import Rule30.DoubleRelayKillPinRingMeet

/-!
The two direct switches and their stationary alarm laws. Arbitrary
eastern cells beyond the guard may also be discarded at the first
switch. The compiler of the unread program is independent of the
choice, the earlier pair and every intervention.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Ring
set_option Elab.async false

def edit (x : Row) (n a : Nat) (j : Int) :=
  Job.adjustRow x n a (Recurrent.toggle (run x (7807*n+a)) j)
def alarm := Flash.alarm 27 0
def Reports (s : Supply) (d : Bool) (h : Test) (z w : Bits) (i t : Nat) :=
  ∃ n,t=seen n ∧ Renew.spin (tag d h) (if n<i then z else w) (n/turns s.later)=none

variable {s : Supply} {d : Bool} {h : Test} {z y w : Bits} {k i a : Nat} {r : Row}

theorem one (x : Row) (n a : Nat) (j u : Int) :
    edit x n a j (7807*n+a) u≠run x (7807*n+a) u ↔ u=j := by
  rw [edit,Job.adjustRow,if_neg (by omega),Nat.sub_self,run,Recurrent.toggle_one]

theorem reports (z : Bits) (g : Job.Join (schedule s d h) (state s d h w) i a r)
    (l : a≤884) (t : Nat) :
    alarm.fires (Job.adjustRow (row s d h z) i a r t) ↔ Reports s d h z w i t := by
  have u := g.all (path _ _ _ _) (path s d h z) l 0 t
  rw [begin] at u
  rw [alarm,row,u,Reports]
  apply exists_congr
  intro n
  apply and_congr_right
  intro _
  split <;> apply stopped

theorem discarded (e : Renew.spin (tag d h) z k=some y)
    (west : ∀ j< -303, r j=pin s (row s d h z) k j) (guard : r (-302)=true)
    (dest : result s (tag d h) w (finished s k)=act (d ^^ r (-303))) :
    Job.Join (schedule s d h) (state s d h w) (finished s k) 659 r := by
  have t := (coded s (isolated s e west guard)).2.2
  rw [←run_add,←dest] at t
  exact t

theorem changed (s : Supply) (e : Renew.spin (tag d h) z k=some y)
    (dest : result s (tag d h) w (finished s k)=act (!(choice d h y))) :
    let x := row s d h z
    let n := finished s k
    Job.Join (schedule s d h) (state s d h w) n 659 (toggle (pin s x k)) ∧
    Job.Join (schedule s d h) (state s d h w) n 689 (Recurrent.toggle (command s x k) (-321)) := by
  obtain ⟨a,b⟩ := altered s e
  have u := (coded s a).2.2
  have v := (coded s b).2.2
  rw [←run_add,←dest] at u
  rw [←dest] at v
  exact ⟨u,v⟩

theorem sameAlarm (s : Supply) (e : Renew.spin (tag d h) z k=some y)
    (dest : result s (tag d h) w (finished s k)=act (!(choice d h y))) (t : Nat) :
    let x := row s d h z
    let n := finished s k
    (alarm.fires (edit x n 659 (-303) t) ↔ Reports s d h z w n t) ∧
    (alarm.fires (edit x n 689 (-321) t) ↔ Reports s d h z w n t) := by
  obtain ⟨a,b⟩ := changed s e dest
  exact ⟨reports z a (by decide) t,reports z b (by decide) t⟩

theorem plain (h : Test) : tag false h=logic h := by
  funext x
  simp [tag,choice,logic]

theorem running (k : Nat) :
    Renew.spin (tag false nand) (pick true) k=some (pick true) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Renew.spin,ih];rfl

theorem result11 (s : Supply) (k : Nat) :
    result s (tag false nand) both (finished s k)=act false := by
  rw [plain,show act false=0 by rfl,stopped,finished,(clock _ _ _ (positive _)).1,criterion]
  exact ⟨rfl,by omega⟩

theorem interrupted (s : Supply) (k t : Nat) :
    let x := row s false nand (pick true)
    let n := finished s k
    let later := ∃ m,t=seen m ∧ n≤m
    (alarm.fires (edit x n 659 (-303) t) ↔ later) ∧
    (alarm.fires (edit x n 689 (-321) t) ↔ later) := by
  have f : Reports s false nand (pick true) both (finished s k) t ↔
      ∃ m,t=seen m ∧ finished s k≤m := by
    apply exists_congr
    intro m
    apply and_congr_right
    intro _
    split
    · rename_i u
      rw [running]
      simp;omega
    rename_i u
    rw [plain,criterion]
    have l : turns s.later≤m := by
      have a : turns s.later≤finished s k := by
        rw [finished,index,Nat.mul_succ];omega
      omega
    exact iff_of_true ⟨rfl,Nat.div_pos l (positive _)⟩ (by omega)
  have a := sameAlarm s (running k) (result11 s k) t
  dsimp only at a
  rwa [f] at a

theorem restored (s : Supply) (t : Nat) :
    let x := row s false nand both
    let n := finished s 0
    ¬alarm.fires (edit x n 659 (-303) t) ∧ ¬alarm.fires (edit x n 689 (-321) t) := by
  have a : Renew.spin (tag false nand) both 0=some both := rfl
  have v : result s (tag false nand) (pick true) (finished s 0)=act true := by
    rw [finished,atTime _ _ _ _ _ (positive _),running,opened]
    rfl
  have b := sameAlarm s a v t
  have no : ¬Reports s false nand both (pick true) (finished s 0) t := by
    rintro ⟨n,_,l⟩
    split at l
    · rename_i u
      rw [finished,index,Nat.mul_one,Nat.add_zero] at u
      rw [Nat.div_eq_of_lt u] at l
      contradiction
    rw [running] at l
    contradiction
  exact ⟨fun u => no (b.1.mp u),fun u => no (b.2.mp u)⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Admission.Fresh.KillPin.Ring
