import Rule30.CopperGuardPier

/-!
Test one fixed temporal window at every tick. A high in its first
eleven positions excludes the initial blank front and header. The
last position is compared with the one eleven ticks earlier.
-/
namespace Rule30.Copper.GuardPier
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock raw)
open Queue.Binary (age body)
open Queue.Flare (Base gate terminal Socket same inspect)
open Queue.Flare.Mill (slide slideRun)
open CTS (Program)
open Ruler (frame)
set_option maxRecDepth 8192
set_option Elab.async false
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (elapsed Loaded Move parse)
open Queue.Flare.Focus (train)
open DoubleRelay.Bobbin
open GuardChime
open GuardPrompt (ray basis)

variable (p : Program)

def span := endAt p+22
def Alarm (x : Row) (t : Nat) :=
  span p≤t ∧ (∃k<11,run x (t-span p+k) 0=true) ∧
    run x t 0≠run x (t-11) 0
def FirstAlarm (x : Row) (t : Nat) := Alarm p x t ∧ ∀s<t,¬Alarm p x s
def Sounds (x : Row) := ∃t,Alarm p x t

theorem silence {i : Int} (l : i≤0) (a : Nat) : ¬Sounds p (load p a i) := by
  rintro ⟨t,m,_,g⟩
  have d : 11≤t := by unfold span at m;omega
  apply g
  simpa only [Nat.sub_add_cancel d] using quiet p a i l (t-11)

theorem high (v : Nat) : ∃k<11, run (stock p) (v+k) 0=true := by
  let k := 10-(v+9)%11
  have l : k<11 := by unfold k;omega
  have d : (v+k)%11=1 := by unfold k;omega
  obtain ⟨a,b⟩ := clean p
  exact ⟨k,l,by rw [(a.protected b _).1 _ (by decide),d];decide +kernel⟩

theorem armed {a u j k : Nat} (l : 25≤j) (d : span p≤time p j)
    (h : distance p a+u=period p*(2^j*(2*k+1))) :
    FirstAlarm p (load p a (↑(period p*(2^j*(2*k+1))))) (u+time p j) := by
  let x := load p a (↑(period p*(2^j*(2*k+1))))
  let y := view p (2^j*(2*k+1))
  have e (s : Nat) : run x (u+s) 0=run y s 0 := by
    rw [run_add,show run x u=y from fromClock p a h]
  have m : 11≤time p j := (deep p l).1
  obtain ⟨f,g⟩ : GuardChime.First y (time p j) := first p l k
  change FirstAlarm p x _
  refine ⟨⟨by omega,?_,?_⟩,?_⟩
  · obtain ⟨b,r,t⟩ := high p (time p j-span p)
    refine ⟨b,r,?_⟩
    have v := shifted p 0 j k
    rw [Nat.zero_add] at v
    rw [show u+time p j-span p+b=u+(time p j-span p+b) by omega,e]
    apply Eq.trans ((arriving p l v).1 _ (by unfold span at *;omega))
    rw [view,Clock.zero]
    exact t
  · rw [show u+time p j-11=u+(time p j-11) by omega,e,e]
    exact f.2
  rintro t z ⟨s,⟨b,r,q⟩,w⟩
  have a0 : u+11≤t := by
    apply Nat.le_of_not_gt
    intro lt
    have v : run x (t-span p+b) 0=false :=
      startup p a _ _ (by unfold span at *;omega)
    rw [v] at q
    exact Bool.noConfusion q
  apply g (t-u) (by omega)
  refine ⟨by omega,?_⟩
  rw [←e,←e,show u+(t-u)=t by omega,show u+(t-u-11)=t-11 by omega]
  exact w

end Rule30.Copper.GuardPier
