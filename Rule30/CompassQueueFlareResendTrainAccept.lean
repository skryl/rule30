import Rule30.CompassQueueFlareResendTrain

/-! A repeated packet separated by a nonmultiple of eleven forces
a report. An off-phase miss can only end at phase seven. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Train

open Fast (Clock Top)
open Center.Reverse (word short tail crop)
open Center (word_bit)
open Port (Rest doubleLow)
open Ruler (frame)
set_option Elab.async false
variable {x : Row} {a : Int} {n i j k t u : Nat}

theorem zero (p : packet x a) : word (Rule30.step x) (a+9) 4=0 := by
  have l : x (a+8)=true := by
    have b := word_bit x (a+8) (show 0<6 by decide)
    rw [Int.natCast_zero,Int.add_zero,show word x (a+8) 6=47 from p] at b
    exact b.symm
  have v := tail x (a+8) 5
  rw [show word x (a+8) 6=47 from p,show a+8+1=a+9 by omega] at v
  have w := Center.Masks.word_next x (a+8) 4
  rw [show a+8+1=a+9 by omega,l,←v] at w
  exact w.trans (by decide)

theorem raw (p : packet x a) : Port.raw (Rule30.step x) a := by
  have u := word_bit (Rule30.step x) (a+9) (show 0<4 by decide)
  have v := word_bit (Rule30.step x) (a+9) (show 1<4 by decide)
  rw [zero p,Int.natCast_zero,Int.add_zero] at u
  rw [zero p,show a+9+↑(1:Nat)=a+10 by omega] at v
  exact ⟨u.symm,v.symm⟩

theorem earlier (h : Rest x a) (e : ∀ i≤t,¬Port.pulse (run x i) a) :
    ∀ k,11*k+9≤t → ¬doubleLow x a k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro l z
    exact e _ l (h.start ⟨z,fun i hi => ih i hi (by omega)⟩).1

theorem miss (h : Rest x a) (g : opened x a j) (l : 11*j+9≤t)
    (p : packet (run x t) a) (e : ∀ i≤t+1,¬Port.pulse (run x i) a) :
    t%11=6 := by
  let m := (t-9)/11
  let r := (t-9)%11
  have u : ∀ i≤m,¬doubleLow x a i := fun i b => earlier h e i (by unfold m at b;omega)
  have v := stays h g (k:=m) (by unfold m;omega) (fun i b => u i (by omega))
  have b := window h v u (show r≤10 by unfold r;omega)
  rw [show 11*m+9+r=t by unfold m r;omega] at b
  rcases recognizes b (by unfold r;omega) p with f|f
  · unfold r at f;omega
  have ph := (h.phase (t:=t+1) (fun i b => earlier h e i (by omega))).mpr
    (by unfold r at f;omega)
  exact False.elim (e _ (by omega) ⟨ph,raw p⟩)

theorem receives (h : Rest x (site n)) (g : opened x (site n) j)
    (l : 11*j+9≤u) (s : u<t) (p : packet (run x u) (site n))
    (q : packet (run x t) (site n)) (d : (t-u)%11≠0) :
    ∃ i≤t+31+26*n,Column.Heartbeat.breaks x i := by
  have z : ∃ k≤t+1,Port.firstPulse x (site n) k := by
    apply Classical.byContradiction
    intro y
    have e : ∀ i≤t+1,¬Port.pulse (run x i) (site n) := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hi b
        exact y ⟨i,hi,b,fun r hr => ih r hr (by omega)⟩
    have f := miss h g l p (fun i hi => e i (by omega))
    have b := miss h g (by omega : 11*j+9≤t) q e
    omega
  obtain ⟨k,m,w⟩ := z
  refine ⟨k+30+26*n,by omega,?_⟩
  rw [Column.Heartbeat.first_miss h.ready.armed,h.delay]
  exact ⟨k,w,by omega⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Train
