import Rule30.LampStopSailLanding

/-! At the final observation the last idle packet has just reached
the register. The unused continuation of that collision fixes the
seventeenth site needed by the cursor intervention. -/
namespace Rule30.LampStop.Sail
open Packet TritLatch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2300000

variable {bs : Word} {n : Nat}

theorem command (bs : Word) (n : Nat) (a b : Commands) (c : Fin 3)
    (g : commands bs n=a++c::b) :
    Has (run ((code n).row bs) (216*a.length))
      (origin (width bs.length n-a.length)-326) 326 (trit.command c) := by
  let m := (commands bs n).length
  have w : a.length+1≤m := by unfold m;rw [g,List.length_append,List.length_cons];omega
  have q := ((prepared (stateBit true) (commands bs n)).run trit_valid a.length).tape 0
  have p : future (commands bs n) (0+a.length)=c := by
    rw [future,g,Machine.stream_append,Machine.stream_after];rfl
  have k : trit.start (trit.position (origin m) a.length) 0=origin (m-a.length)-326 := by
    change origin m+(a.length:Int)*((216:Int)-326)-326*(0+1)=_
    rw [show (216:Int)-326= -110 by decide]
    unfold origin;omega
  rw [p,show trit.ticks=216 from rfl,k] at q
  have u := (carries (loader n) bs).run (t:=216*a.length) (by
    change _≤216*m;omega)
  rw [←full,code]
  intro i l
  rw [u _ (by change 1-↑(216*m-216*a.length:Nat)≤origin (m-a.length)-326+↑i
              unfold origin;omega)]
  exact q _ l

theorem previous (bs : Word) (n : Nat) :
    ∃ a : Commands,sectionAt bs n=a++[0] := by
  have g : span bs.length<cycle bs.length := Nat.lt_two_pow_self
  have e : cycle bs.length≤half bs.length n := by rw [half,Nat.succ_mul];omega
  have u : 0<2*delay bs.length n := by unfold delay;unfold span at g;omega
  refine ⟨Shuttle.script (Shuttle.stream bs) ++ List.replicate (2*delay bs.length n-1) 0,?_⟩
  rw [sectionAt,idle,List.append_assoc,show ([0]:Commands)=List.replicate 1 0 from rfl,
    List.replicate_append_replicate,show 2*delay bs.length n-1+1=2*delay bs.length n by omega]

theorem backward {s : Fin 3} {p : Bool} (h : trit.execute s [0]=stateBit p) : s=stateBit (!p) := by
  have g : ∀ t : Fin 3,∀ a : Bool,trit.execute t [0]=stateBit a → t=stateBit (!a) := by
    decide +kernel
  exact g _ _ h

theorem ready (bs : Word) (n : Nat) :
    Has (run ((code n).row bs) (ticks bs.length n)) (-215) 343 (entire (Shuttle.parity bs)) := by
  have left := command bs n (sectionAt bs n) [] 0 rfl
  rw [size,width,Nat.add_sub_cancel_left,show origin 1-326= -215 by rfl] at left
  apply left.append (m:=17) (b:=extended (Shuttle.parity bs))
  obtain ⟨a,g⟩ := previous bs n
  have q : commands bs n=a++[0,0] := by rw [commands,g,List.append_assoc];rfl
  have j := (loaded n bs).read _ _ q
  have t := phase bs n
  rw [g,Machine.execute_append] at t
  have l := size bs n
  rw [g,List.length_append,show ([0]:Commands).length=1 from rfl] at l
  have d : width bs.length n-a.length=2 := by unfold width;omega
  have r := j.reg
  rw [backward t,Nat.zero_add,Loom.center,d] at r
  have f := command bs n a [0] 0 q
  rw [d,show origin 2-326= -105 by rfl] at f
  have u := extra (p:=Shuttle.parity bs)
    (f.append (m:=16) (b:=trit.state (stateBit (!Shuttle.parity bs))) r)
  rw [←run_add,show 216*a.length+216=216*checkpoint bs.length n by omega] at u
  exact u

theorem pilot (bs : Word) (n : Nat) :
    Controller (run ((code n).row bs) (atTime bs.length n)) 214 (atTime bs.length n) := by
  have g := follows (controls (loader n) bs) (carries _ _)
    (approaches _ (prepared _ _)) (t:=atTime bs.length n)
    (by simp only [loader,full,atTime,ticks,width];omega)
  rw [show 216*(loader n bs).2.length-atTime bs.length n=214 by
    simp only [loader,full,atTime,ticks,width];omega] at g
  exact g

end Rule30.LampStop.Sail
