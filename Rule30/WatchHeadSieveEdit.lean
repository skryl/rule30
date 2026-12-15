import Rule30.WatchHeadSieveTrial

/-! Independent single-cell diagnostics. Each comparison begins on an
ordinary trajectory. No change is made in either original experiment. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
open Watched.Control (build)

private def mute (m n x : Nat) :=
  decide (ready x) && inspect m (fun u => avoid endSafe n 0 (pack u)) (x/2^28)

private theorem quietEnd {m n t k x : Nat} (l : t+k=20) (p : n%10=0)
    (h : avoid (mute m n) k t x=true) :
    ¬guarded.eventually (build (Watched.Control.ground t) x) := by
  apply avoids h
  rw [l,show Watched.Control.ground 20=Watched.Control.ground 0 from
    (Watched.Control.period 10).trans (Watched.Control.period 0)]
  intro y e
  rw [mute,Bool.and_eq_true,decide_eq_true_eq] at e
  obtain ⟨w,_,a,d,_⟩ := through e.1.2 e.2
  have f : build (Watched.Control.ground 0) y=installed (y/2^28) := by
    rw [installed,pack,←e.1.1,Nat.mod_add_div]
  rw [f]
  exact d.reject (rejected a (by omega))

private def changed (z : Nat) := avoid (mute 933 650) 4 16 (word z 16 ^^^ 2^3179)
private def lowered (z : Nat) := avoid (mute 105 480) 7 13 (word z 13 ^^^ 2^28)
private def good (x : Nat) :=
  decide (field 20 x) && gate (x >>> 26) && (upper (x >>> 26) 16%128==1)
private def raised (z : Nat) := count good 7 13 (word z 13 ^^^ 2^28)

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

private theorem atWrite : inspect 156 changed (fuel true)=true := by decide +kernel
private theorem atOne : inspect 861 lowered (fuel true)=true := by decide +kernel
private theorem atZero : inspect 861 raised (fuel false)=true := by decide +kernel

theorem suppression : ¬guarded.eventually edited := by
  obtain ⟨z,v,h,u,_⟩ := through (Sentry.lawful true) atWrite
  rw [edited,placed,show 3136=20*156+16 by decide,run_add,u.eq,(Sentry.stage v _ (by decide)).2,
    show (3180:Int)=1+↑(3179:Nat) by decide,rev]
  exact quietEnd (m:=933) (n:=650) (t:=16) (k:=4) (by decide) (by decide) h

theorem reversed (v : Bool) :
    guarded.eventually (flip (readout v) 29) ↔ v=false := by
  cases v
  · obtain ⟨z,a,h,u,_⟩ := through (Sentry.lawful false) atZero
    rw [readout,placed,show 17233=20*861+13 by decide,run_add,u.eq,(Sentry.stage a _ (by decide)).2,
      show (29:Int)=1+↑(28:Nat) by decide,rev]
    obtain ⟨x,p,d⟩ := last (m:=7) (t:=13) (by decide) h
    rw [good,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at p
    obtain ⟨r,f⟩ := leaves p.1.1
    have e : waiting x=station (x >>> 26) := by rw [station,←f]
    exact ⟨fun _ => rfl,fun _ => ⟨7+16,by rw [run_add,d.eq,e,qualified r];exact ⟨p.1.2,p.2⟩⟩⟩
  obtain ⟨z,a,h,u,_⟩ := through (Sentry.lawful true) atOne
  rw [readout,placed,show 17233=20*861+13 by decide,run_add,u.eq,(Sentry.stage a _ (by decide)).2,
    show (29:Int)=1+↑(28:Nat) by decide,rev]
  have k := quietEnd (m:=105) (n:=480) (t:=13) (k:=7) (by decide) (by decide) h
  exact ⟨fun g => False.elim (k g),fun g => False.elim (Bool.false_ne_true g.symm)⟩

theorem sent (b : Bool) :
    guarded.eventually (trial (run (board true).x 3136) 3180 b) ↔ b=false := by
  cases b
  · have e := sender true
    change run (board true).x 3136 3180=false at e
    rw [←e,identity]
    exact ⟨fun _ => rfl,fun _ => ⟨21540,by rw [←run_add];exact positive.2.2.2.1.1⟩⟩
  have e : (!(run (board true).x 3136 3180))=true := by rw [sender];rfl
  have f : trial (run (board true).x 3136) 3180 true=edited := by rw [edited,flip,e]
  rw [f]
  exact ⟨fun g => False.elim (suppression g),fun g => False.elim (Bool.false_ne_true g.symm)⟩

theorem received (v b : Bool) :
    guarded.eventually (trial (readout v) 29 b) ↔ b=true := by
  by_cases a : b=v
  · subst b
    have h := identity (readout v) 29
    rw [delivery] at h
    rw [h]
    cases v
    · exact ⟨fun ⟨t,p⟩ => False.elim (negative.2.2.1 ⟨17233+t,by rw [run_add];exact p⟩),
        fun g => False.elim (Bool.false_ne_true g)⟩
    exact ⟨fun _ => rfl,fun _ => ⟨7443,by rw [readout,←run_add];exact positive.2.2.2.1.1⟩⟩
  have e : (!v)=b := by cases v <;> cases b <;> simp_all
  have g := reversed v
  rw [flip,delivery,e] at g
  rw [g,←e,Bool.not_eq_true']

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Sieve
