import Rule30.WatchLoad

/-!
The loaded result can immediately drive more writes and tests.
No reset is performed between the read and its consumer.
-/
namespace Rule30.Watched.Control.Store.Replay

open Gates (Op result)

theorem chain (g : Op) (a b : Bool) (ops : List Instruction) (cs : List Nat)
    (w : Nat) (r : runs ops (result g a b)) :
    Held (memory ops (finish g w a b)) (values ops (result g a b)) ∧
    Gap (stage g a b (train ops cs) w) (2900+100*ops.length)
        (input cs (memory ops (finish g w a b))) := by
  obtain ⟨h,k⟩ := load g a b (train ops cs) w
  obtain ⟨s,t⟩ := continuation ops cs h r
  exact ⟨s,k.trans t⟩

theorem write_back (g : Op) (a b c : Bool) (cs : List Nat) (w : Nat) :
    let s := stage g a b (packet (.nand c)++cs) w
    run s 2900 2=result g a b ∧ run s 2900 (-5)=c ∧
    run s 3000 2=(!(run s 2694 (access g) && run s 2900 (-5))) ∧
    Held (update (.nand c) (finish g w a b)) (!(result g a b && c)) ∧
    Gap s 3000 (input cs (update (.nand c) (finish g w a b))) := by
  dsimp only
  obtain ⟨h,k⟩ := load g a b (packet (.nand c)++cs) w
  obtain ⟨u,v⟩ := apply_instruction (.nand c) cs h rfl
  have t := k.trans v
  refine ⟨loaded _ _ _ _ _,by rw [k.eq,data],?_,u,t⟩
  rw [show 3000=2900+100 by decide,t.eq,stored _ u,simultaneous,k.eq,data]
  rfl

theorem schedule (g : Op) (a b : Bool) (ops : List Instruction) (w : Nat) :
    let s := stage g a b (train ops probe) w
    match verdict ops (result g a b) with
    | none => ¬ alarm.eventually s
    | some i => First s (2900+100*i+1) := by
  obtain ⟨h,k⟩ := load g a b (train ops probe) w
  have y := exact_time ops h
  cases e : verdict ops (result g a b) <;> rw [e] at y
  · exact mt k.eventual.mp y
  rename_i i
  have p := k.completes (n:=100*i+1) y
  rw [←Nat.add_assoc] at p
  exact p

theorem terminal (g : Op) (a b c : Bool) (w : Nat) :
    let s := stage g a b (packet (.nand c)++probe) w
    if !(result g a b && c) then First s 3001 else ¬ alarm.eventually s := by
  dsimp only
  obtain ⟨_,_,_,h,k⟩ := write_back g a b c probe w
  cases e : (!(result g a b && c)) <;> rw [e] at h
  · exact mt k.eventual.mp (skip h.value)
  have p := k.completes (take h.value)
  rw [show 3000+1=3001 by decide] at p
  exact p

end Rule30.Watched.Control.Store.Replay
