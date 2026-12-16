import Rule30.CompassQueueFlareAnchorTable

/-! The same panel and clock implement every command on all four tapes. On the unaltered 01 run they give the freshly generated tape forever. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Anchor

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

open Mill (slide slideRun slideWord)
open Center (word_bit)
open Center.Reverse (word short)
open Drift.Scan.Switch (field)

variable {x : Row} {q n j t : Nat} {a b : Bool}

theorem clocked (h : Ready x q) (p : t<due 0 b) :
    trace (load x q a b) 2 t=beat t := by
  by_cases r : a=true ∨ b=false
  · exact (signal h r).1 _ (by unfold due at *;omega)
  have g : a=false ∧ b=true := by cases a <;> cases b <;> simp_all
  rw [g.1,g.2,identity h];exact h.silent _

theorem synced (h : Ready x q) (p : t<due 0 b) (u : t≤6) :
    key (load x q a b) q t=
      extracted (data a b (strip x q)) t+16*(twice beat t).toNat := by
  rw [key,visible h _ _ u,twice,clocked h p,clocked h (by omega : t-1<due 0 b)];rfl

theorem verified (h : Ready x q) (l : j≤count a b) :
    sample x q a b j=Drift.source a b j ∧
    (¬CTS.halted (Drift.source a b j) →
      stamp a b (j+1)=stamp a b j+wait (reading x q a b j)) := by
  have z := short x (atSite q 6) 10
  rw [show (2:Nat)^10=1024 by decide] at z
  have v := table ⟨strip x q,z⟩ h.mask a b ⟨j,by omega⟩
  dsimp only at v
  rw [sample,reading,synced h v.2.1 v.1]
  exact ⟨Duet.eq_cfg v.2.2.1,v.2.2.2⟩

theorem loop (h : Ready x q) (j : Nat) :
    reading x q false true j=if j%2=0 then 15 else 16 := by
  have v := h.lap (j/2)
  have p : twice (trace x 2) (stamp false true j)=decide (j%2=1) := by
    rw [twice,h.silent _,h.silent _]
    by_cases e : j=0
    · subst j;decide
    rw [decide_eq_true (by simp [stamp];omega : 0<stamp false true j),Bool.true_and,
      beat,beat,show 1+(stamp false true j-1)=11*(j/2)+j%2 by simp [stamp];omega,
      show 1+stamp false true j=11*(j/2)+(1+j%2) by simp [stamp];omega,
      Mill.Socket.cycle,Mill.Socket.cycle]
    rcases (show j%2=0 ∨ j%2=1 by omega) with k|k <;> rw [k] <;> decide
  rw [reading,key,identity h,p,show stamp false true j=11*(j/2)+j%2 by rfl,run_add]
  obtain ⟨_,b,r,_,_,_,a,u⟩ := v.bits
  by_cases e : j%2=0
  · rw [e,run,panel,b,r,a,u,if_pos rfl];decide
  have f := transfer v false true
  rw [identity v] at f
  have m := congrFun f (atSite q 9)
  have n := congrFun f (atSite q 4)
  rw [child,put,if_pos rfl] at m
  rw [child,put,if_neg (by unfold atSite;omega),put,if_pos rfl] at n
  rw [if_neg e,show j%2=1 by omega,run,run,panel,m,n,Rule30.step,Rule30.step,
    show atSite q 3-1=atSite q 2 by unfold atSite;omega,
    show atSite q 8-1=atSite q 7 by unfold atSite;omega,
    v.bits.1,v.bits.2.2.2.2.2.1,b,a,localRule,localRule,Bool.true_or,Bool.true_or]
  decide

theorem runs (h : Ready x q) (l : Drift.active a b j) :
    sample x q a b j=Drift.source a b j ∧
    (¬CTS.halted (Drift.source a b j) →
      stamp a b (j+1)=stamp a b j+wait (reading x q a b j)) := by
  by_cases p : a=true ∨ b=false
  · exact verified h (by
      rw [count,if_pos (by cases a <;> cases b <;> simp_all)]
      exact Nat.le_of_not_gt (fun g => l _ g (Duet.stopped p).2.1))
  have c : a=false ∧ b=true := by cases a <;> cases b <;> simp_all
  rw [c.1,c.2,sample,loop h,Drift.alternate]
  by_cases e : j%2=0
  · rw [if_pos e,if_pos e]
    refine ⟨rfl,fun _ => ?_⟩
    change 11*((j+1)/2)+(j+1)%2=11*(j/2)+j%2+1;omega
  rw [if_neg e,if_neg e]
  refine ⟨rfl,fun _ => ?_⟩
  change 11*((j+1)/2)+(j+1)%2=11*(j/2)+j%2+10;omega

theorem transition (h : Ready x q) (l : Drift.active a b (j+1)) :
    sample x q a b (j+1)=CTS.next (sample x q a b j) := by
  rw [(runs h l).1,(runs h (show Drift.active a b j from fun _ z => l _ (by omega))).1]
  exact Duet.advance ..

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Anchor
