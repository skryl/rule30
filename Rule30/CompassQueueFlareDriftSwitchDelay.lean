import Rule30.CompassQueueFlareDriftSwitchSend

/-! A different controlled source model uses the very same width-m observation grid. On one unmodified orbit a remote literal signal can arrive after any number of productive laps, replacing exactly the first symbol of a newly written pair. That replacement is an extra operation beyond the two ordinary tag rules. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan.Switch

open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice)
open Mill.Socket (bare clock Quiet Hit)
set_option Elab.async false

open Duet (Word Cfg)

open Mill (slide slideRun slideWord)
open Bell.Crest.Scan.Relay (Contact)
open Center (word_bit)
open Center.Reverse (word short)

variable {m n j q k t : Nat}

def launchIndex (m n : Nat) := 2*n+last m
def row (m n : Nat) := yes (launchIndex m n)
def sent (m n t : Nat) := readAt m (row m n) t

theorem near (x : Row) (r q : Nat) (h : BandAt x q) (u : r<q) : found x r=false := by
  obtain ⟨b,_,f⟩ := pins (q:=q) h
  rw [found,lit,b]
  by_cases g : even r=even q
  · simp [g,f r u g]
  simp [Ne.symm g]

theorem picture (e : k%2=m%2) (h : t≤k) :
    BandAt (run (yes k) (tickAt m t)) (k-t) := by
  have a : even (m+t)=even (k-t) := by simp only [even,decide_eq_decide];omega
  let z := if even (k-t) then 17 else 16
  have g : z=17 ∨ z=16 := by unfold z;split <;> simp
  have u : (572*t+z)%26=z := by omega
  rw [show tickAt m t=33+(572*t+z) by rw [tickAt,a];unfold z;split <;> omega]
  have v := travels k (572*t+z)
  rw [Wave,u,show center (site (22*k)) (572*t+z)=1+286*↑(k-t:Nat)
    by unfold center site;omega] at v
  exact v.phase ((modulo _).trans (by rw [u]))

theorem arriving {x : Row} (h : BandAt x q) (l : q≤last m) : view m x=state m q := by
  rw [view,(correct l h).2]

theorem fullTime (m n : Nat) : (launchIndex m n)%2=m%2 := by
  unfold launchIndex last;omega

theorem before (h : t<2*n) (m : Nat) : sent m n t=steady m t := by
  have w := picture (fullTime m n) (by unfold launchIndex;omega : t≤launchIndex m n)
  have r : locate (run (row m n) (tickAt m t)) (last m)=none :=
    clear (fun q g => near _ _ _ w (by unfold launchIndex;omega))
  rw [sent,readAt,view,r]
  dsimp only
  have u := pins (q:=launchIndex m n-t) w
  rw [row,u.1,steady]
  have e : even (launchIndex m n-t)=even m ↔ t%2=0 := by
    simp only [even,decide_eq_decide]
    unfold launchIndex last;omega
  simp only [e]

theorem following (h : t≤last m) (n : Nat) :
    sent m n (2*n+t)=source (data m m) t := by
  have e : launchIndex m n-(2*n+t)=last m-t := by unfold launchIndex;omega
  have v := picture (fullTime m n) (by unfold launchIndex;omega : 2*n+t≤launchIndex m n)
  have g : span m m=last m := by unfold span last;omega
  rw [sent,readAt,row,arriving v (by omega),written (Nat.le_refl m) (by omega),e,g]

theorem tail (m n : Nat) :
    let a := sent m (n+1) (2*n+1)
    let b := sent m (n+1) (2*n+2)
    let c := readAt m bare (2*n+2)
    a=Scan.high (true::pairs m) ∧ (CTS.next a).tape=pairs m++[false,true] ∧
    b=Scan.low (pairs m++[true,true]) ∧ c=CTS.next a := by
  dsimp only
  rw [before (by omega : 2*n+1<2*(n+1)),steady,if_neg (by omega),negative,steady,if_pos (by omega),
    show 2*n+2=2*(n+1)+0 by omega,following (by unfold last;omega),Scan.high_one]
  have u : source (data m m) 0=Scan.low (pairs m++[true,true]) := by
    rw [source,iterateSource,data,Nat.sub_self];rfl
  rw [u,pairs_end]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem dated (m n : Nat) : tickAt m (launchIndex m n)=date (launchIndex m n) := by
  rw [tickAt,if_pos (by simp only [even,decide_eq_true_eq];unfold launchIndex last;omega),date]
  omega

theorem coincidence (m n : Nat) :
    let k := launchIndex m n
    let x := row m n
    First (fun j => CTS.halted (sent m n j)) k ∧
      First (double (trace x 2)) (tickAt m k) ∧
      ∀j<k,tickAt m (j+1)=tickAt m j+wait (run x (tickAt m j) 2) := by
  dsimp only
  rw [dated]
  refine ⟨⟨?_,?_⟩,(signal _).first,fun _ l => synchronized _ l⟩
  · dsimp only
    rw [launchIndex,following (Nat.le_refl _),←show span m m=last m by unfold span last;omega]
    exact (exactly (Nat.le_refl m)).1.1
  intro j h
  dsimp only
  by_cases b : j<2*n
  · rw [before b];exact (steady_step _ _).1
  rw [show j=2*n+(j-2*n) by omega,following (by unfold launchIndex at h;omega)]
  exact (exactly (Nat.le_refl m)).1.2 _ (by unfold launchIndex last at h;unfold span;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan.Switch
