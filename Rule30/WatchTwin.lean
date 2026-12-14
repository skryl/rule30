import Rule30.WatchDual

/-!
An unedited orbit writes the two slots, consumes the pair at a
second decoder and restores the pending program. Another NAND
or test can follow immediately.
-/
namespace Rule30.Watched.Control.Store.Replay.Dual

open Gates (Op result)

def seedRow (g : Op) (a b : Bool) (cs : List Nat) (w : Nat) :=
  input (setup a b++(action g++cs)) w

def product (g : Op) (a b : Bool) (w : Nat) := output g (origin a b w)

theorem live (g : Op) (a b : Bool) (cs : List Nat) (w : Nat) :
    Held (product g a b w) (result g (a ^^ b) (!a)) ∧
    Gap (seedRow g a b cs w) 6000 (input cs (product g a b w)) := by
  obtain ⟨p,t⟩ := prepare a b (action g++cs) w
  obtain ⟨u,_,v⟩ := replace p g cs
  exact ⟨u,t.trans v⟩

theorem track (g : Op) (a b : Bool) (cs : List Nat) (w : Nat) :
    let s := seedRow g a b cs w
    run s 5600 2=(a ^^ b) ∧ run s 5600 10=(!a) ∧
    run s 5700 2=false ∧
    run s 5700 64=run s 5600 2 ∧ run s 5700 100=run s 5600 10 ∧
    run s 6000 2=result g (run s 5600 2) (run s 5600 10) ∧
    run s 6000 10=run s 5600 10 := by
  obtain ⟨p,t⟩ := prepare a b (action g++cs) w
  obtain ⟨i,j,x,y⟩ := accepts p g cs
  obtain ⟨k,u,v,_⟩ := displaced p g cs
  dsimp only [seedRow]
  rw [show 5700=5600+100 by decide,show 6000=5600+400 by decide,run_add,run_add,t.eq]
  exact ⟨i,j,k,u.trans i.symm,v.trans j.symm,x,y⟩

theorem continue_with (g : Op) (a b : Bool) (ops : List Instruction)
    (cs : List Nat) (w : Nat) (r : runs ops (result g (a ^^ b) (!a))) :
    Held (memory ops (product g a b w)) (values ops (result g (a ^^ b) (!a))) ∧
    Gap (seedRow g a b (train ops cs) w) (6000+100*ops.length)
      (input cs (memory ops (product g a b w))) := by
  obtain ⟨h,k⟩ := live g a b (train ops cs) w
  obtain ⟨s,t⟩ := continuation ops cs h r
  exact ⟨s,k.trans t⟩

theorem report_at (g : Op) (a b : Bool) (w : Nat) :
    let s := seedRow g a b probe w
    if result g (a ^^ b) (!a) then First s 6001 else ¬ alarm.eventually s := by
  dsimp only
  obtain ⟨h,k⟩ := live g a b probe w
  cases e : result g (a ^^ b) (!a) <;> rw [e] at h
  · exact mt k.eventual.mp (skip h.value)
  have p := k.completes (take h.value)
  rw [show 6000+1=6001 by decide] at p
  exact p

end Rule30.Watched.Control.Store.Replay.Dual
