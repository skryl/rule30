import Rule30.CompassQueueFlareDriftSwitchLock

/-! The converse controlled edit launches a genuine westbound signal from an arbitrarily late productive contact. It changes the readout from that contact onward and triggers an alarm exactly at the resulting empty tape. -/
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

variable {x : Row} {m k j q t : Nat}

theorem launch (q : Nat) : Wave (flip bare q) (site (22*q)) 2 := by
  have u : Contact (field bare q) true := by rw [clean];exact waiting
  have h := Cut.forcedWave u false
  rw [←coordinates,field,Wave,Band,slideWord,show Cut.lag false=2 by decide] at h
  have w : center (site (22*q)) 2=center (site 0) 2+286*↑q := by unfold center site;omega
  rw [Wave,w]
  refine ⟨?_,h.2⟩
  intro y l
  have v := h.1 (y-286*↑q) (by omega)
  rw [slide,Int.sub_add_cancel] at v
  rw [v]
  congr 1;omega

theorem drive (q : Nat) (l : testAt j≤t) :
    Wave (watch bare j q t) (site (22*q)) (2+(t-testAt j)) := by
  rw [watch,if_neg (by omega),periodic]
  exact (launch q).run _

theorem fired (j q : Nat) : Hit (ring bare j q) (date (j+q)) := by
  have a := signal (j+q)
  refine ⟨?_,?_,a.2.2⟩
  · intro s l
    rw [ring]
    by_cases b : s<testAt j
    · rw [watch,if_pos b];exact Mill.Socket.neutral _
    have d := drive q (by omega : testAt j≤s)
    by_cases c : s=date (j+q)-1
    · rw [c,a.2.2.2.2]
      exact Column.contact (drive q (by unfold testAt date;omega :
        testAt j≤date (j+q)-1)) (by unfold testAt date flightTime;omega)
    rw [Column.incoming d (by unfold date testAt flightTime at *;omega),Column.idle,clock]
    exact same (by unfold Column.offset site testAt;unfold testAt at b;omega)
  rw [ring]
  exact Column.contact (drive q (by unfold date testAt;omega : testAt j≤date (j+q)))
    (by unfold date testAt flightTime;omega)

theorem launched (e : q%2=(m+j)%2) (l : j≤t) (u : t≤j+q) :
    BandAt (watch bare j q (tickAt m t)) (j+q-t) := by
  have a : even (m+t)=even (j+q-t) := by simp only [even,decide_eq_decide];omega
  let z := if even (j+q-t) then 17 else 16
  have g : z=17 ∨ z=16 := by unfold z;split <;> simp
  have d := drive q (by unfold tickAt testAt;split <;> omega : testAt j≤tickAt m t)
  have f : 2+(tickAt m t-testAt j)=572*(t-j)+z := by
    rw [tickAt,a,testAt];unfold z;split <;> omega
  have p : (572*(t-j)+z)%26=z := by omega
  rw [f,Wave,p,show center (site (22*q)) (572*(t-j)+z)=1+286*↑(j+q-t:Nat) by
    unfold center site;omega] at d
  exact d.phase ((modulo _).trans (by rw [p]))

theorem active (s : q≤last m) (e : q%2=(m+j)%2) (l : j≤t) (u : t≤j+q) :
    sample m bare j q t=state m (j+q-t) := by
  have v := correct (m:=m) (by omega : j+q-t≤last m) (launched e l u)
  rw [sample,view,v.2]

theorem due (e : q%2=(m+j)%2) : tickAt m (j+q)=date (j+q) := by
  rw [tickAt,if_pos (by simp only [even,decide_eq_true_eq];omega),date]
  omega

theorem interrupted (s : q≤last m) (e : q%2=(m+j)%2) :
    First (fun t => CTS.halted (sample m bare j q t)) (j+q) ∧
    First (double (ring bare j q)) (tickAt m (j+q)) := by
  rw [due e]
  refine ⟨⟨?_,?_⟩,(fired j q).first⟩
  · dsimp only
    rw [active s e (by omega : j≤j+q) (by omega),Nat.sub_self]
    exact terminal _
  intro t h
  dsimp only
  by_cases b : t<j
  · rw [prior _ _ _ _ _ b,negative]
    exact (steady_step _ _).1
  rw [active s e (by omega : j≤t) (by omega),show j+q-t=j+q-(t+1)+1 by omega]
  exact (state_step _ _ (by omega)).1

theorem after (s : q≤last m) (e : q%2=(m+j)%2) (l : j≤t) (u : t<j+q) :
    Next (sample m bare j q t) (sample m bare j q (t+1)) := by
  rw [active s e l (by omega),active s e (by omega : j≤t+1) (by omega),
    show j+q-t=j+q-(t+1)+1 by omega]
  exact state_step m _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Drift.Scan.Switch
