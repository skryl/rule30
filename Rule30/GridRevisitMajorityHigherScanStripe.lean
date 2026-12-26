import Rule30.GridRevisitMajorityHigherScanBreak

/-! The wake of the moving oscillator obstructs a direct connection
to an alternating strip. This calculation uses only the prior beats.
The last transition need not follow the ordinary rhythm. -/
namespace Rule30.Grid.Revisit.Majority
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field
open Twin.Stage
set_option maxHeartbeats 3800000
set_option Elab.async false
attribute [local irreducible] Rule30.run

namespace Higher.Lever.Sweep.Patch

variable {x : Row} {p : Int} {t : Nat}

theorem wakeTwo (a : read x p=(false,true)) (b : read (run x 1) (p-1)=(false,false)) :
    read (run x 2) p=(true,true) := by
  have u : x p=false := congrArg Prod.fst a
  have v : x (p+1)=true := congrArg Prod.snd a
  have w : run x 1 (p-1)=false := congrArg Prod.fst b
  have z : run x 1 p=false := by
    rw [show p=p-1+1 by omega]
    exact congrArg Prod.snd b
  have g : run x 1 (p+1)=true := by
    rw [Rule30.run,Rule30.run,Rule30.step,show p+1-1=p by omega,u,v,localRule,Bool.true_or]
    rfl
  rw [read,Rule30.run,Rule30.step,Rule30.step,show p+1-1=p by omega,w,z,g,
      localRule,localRule,Bool.true_or]
  rfl

theorem wakeThree (a : read x p=(false,true)) (b : read (run x 1) (p-1)=(false,false))
    (c : read (run x 2) (p-2)=(false,true)) : read (run x 3) p=(false,false) := by
  have d := wakeTwo a b
  have u : run x 2 p=true := congrArg Prod.fst d
  have v : run x 2 (p+1)=true := congrArg Prod.snd d
  have w : run x 2 (p-1)=true := by
    rw [show p-1=p-2+1 by omega]
    exact congrArg Prod.snd c
  rw [read,Rule30.run,Rule30.step,Rule30.step,show p+1-1=p by omega,w,u,v,
      localRule,localRule,Bool.true_or]
  rfl

def Blocked (x : Row) (p : Int) :=
  read x (p+2)=(true,true) ∨ read x (p+3)=(false,false)

theorem wake (l : 4≤t) (a : ∀s,2≤s → s≤t → read (run x s) (p-↑s)=(false,odd s)) :
    Blocked (run x (t+1)) (p-↑(t+1:Nat)) := by
  by_cases e : t%2=0
  · left
    have h := a (t-1) (by omega) (by omega)
    have g := a t (by omega) (by omega)
    rw [odd,decide_eq_true (by omega)] at h
    rw [odd,decide_eq_false (by omega)] at g
    have v : read (run (run x (t-1)) 1) (p-↑(t-1:Nat)-1)=(false,false) := by
      rw [←run_add,show t-1+1=t by omega,show p-↑(t-1:Nat)-1=p-↑t by omega,g]
    have d := wakeTwo h v
    rw [←run_add,show t-1+2=t+1 by omega,show p-↑(t-1:Nat)=p-↑(t+1:Nat)+2 by omega] at d
    exact d
  right
  have h := a (t-2) (by omega) (by omega)
  have g := a (t-1) (by omega) (by omega)
  have f := a t (by omega) (by omega)
  rw [odd,decide_eq_true (by omega)] at h f
  rw [odd,decide_eq_false (by omega)] at g
  have v : read (run (run x (t-2)) 1) (p-↑(t-2:Nat)-1)=(false,false) := by
    rw [←run_add,show t-2+1=t-1 by omega,
      show p-↑(t-2:Nat)-1=p-↑(t-1:Nat) by omega,g]
  have u : read (run (run x (t-2)) 2) (p-↑(t-2:Nat)-2)=(false,true) := by
    rw [←run_add,show t-2+2=t by omega,show p-↑(t-2:Nat)-2=p-↑t by omega,f]
  have d := wakeThree h v u
  rw [←run_add,show t-2+3=t+1 by omega,show p-↑(t-2:Nat)=p-↑(t+1:Nat)+3 by omega] at d
  exact d

theorem Blocked.excludes (h : Blocked x p) (a : Int) :
    ¬∀i : Int,p+2≤i → i≤p+4 → x i=decide ((i-a)%2=0) := by
  intro g
  rcases h with h|h
  · have b : x (p+2)=true := congrArg Prod.fst h
    have c : x (p+2+1)=true := congrArg Prod.snd h
    rw [g _ (by omega) (by omega),decide_eq_true_eq] at b c
    omega
  have b : x (p+3)=false := congrArg Prod.fst h
  have c : x (p+3+1)=false := congrArg Prod.snd h
  rw [g _ (by omega) (by omega),decide_eq_false_iff_not] at b c
  omega

end Higher.Lever.Sweep.Patch
end Rule30.Grid.Revisit.Majority
