import Rule30.DoubleRelayBobbinTrackPostSeamBand

/-! Any periodic preparation matching these courier cells must
pay in preperiod or period. A fixed western exterior fails at
every sufficiently late appointment, already on two samples. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Seam
open TrackChime
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option Elab.async false
set_option maxHeartbeats 1200000
open Resume (Record Board)
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

def Check (d : Record) (x : Row) (m : Nat) :=
  Match x d.date (origin d.hops) d.hops (point d.hops) ∧
  Match x d.date (origin d.hops) d.hops (point d.hops+↑m)

def location (d : Record) := origin d.hops+point d.hops

theorem site (d : Record) :
    location d=160-64360*(d.hops:Int)+offset := by
  unfold location origin point seam
  omega

variable {x : Row} {a q p b : Nat} {d : Record}

theorem controlPeriod : ∃a q : Nat,0<q ∧ Exterior (control 0) a q := by
  obtain ⟨a,q,v,_,e⟩ := Courier.exterior 0
  exact ⟨a,q,v,e⟩

theorem check (h : Placed d x) {m : Nat} (l : m≤64361*d.hops) : Check d x m := by
  have a := range
  constructor
  · apply h
    · unfold point;omega
    exact negative
  apply h
  · unfold point;omega
  unfold point seam
  omega

theorem forced (e : Exterior (control 0) a q) (u : 0<p) (v : 0<q)
    (s : a+p*q≤64361*d.hops) (m : Check d x (p*q)) :
    ∃i : Int,location d-↑d.date≤i ∧ i+↑p≤location d+↑d.date+↑(p*q:Nat) ∧
      x i≠x (i+↑p) := by
  have r : point d.hops+↑(p*q:Nat)< -↑a := by
    unfold point seam
    have f := range.2
    omega
  exact broken (pair e u v r m.1 m.2)

theorem cost (e : Exterior (control 0) a q) (u : 0<p) (v : 0<q)
    (h : Exterior x b p) (f : d.date≤2*d.hops+126) (m : Check d x (p*q)) :
    64358*d.hops≤285+a+b+p*q := by
  by_cases g : a+p*q≤64361*d.hops
  · obtain ⟨i,_,r,w⟩ := forced e u v g m
    rw [site] at r
    have l := range.2
    by_cases z : i+↑p< -↑b
    · have j := whole h _ z
      rw [Int.add_sub_cancel] at j
      exact False.elim (w j)
    omega
  omega

theorem price (e : Exterior (control 0) a q) (u : 0<p) (v : 0<q)
    (h : Exterior x b p) (f : d.date≤2*d.hops+126) (m : Placed d x) :
    64358*d.hops≤285+a+b+p*q := by
  by_cases r : p*q≤64361*d.hops
  · exact cost e u v h f (check m r)
  omega

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

theorem late (e : Exterior (control 0) a q) (u : 0<p) (v : 0<q) (f : Exterior x b p)
    (n : Nat) (s : 285+a+b+p*q<64358*n) :
    ¬Check (Resume.log h n) x (p*q) ∧ ¬Placed (Resume.log h n) x := by
  have z := bounds h n
  constructor
  · intro r
    have l := cost e u v f z.2 r
    omega
  intro r
  have l := price e u v f z.2 r
  omega

theorem finiteBands (u : 0<p) (f : Exterior x b p) :
    ∃N,∀n≥N,¬Placed (Resume.log h n) x := by
  obtain ⟨a,q,v,e⟩ := controlPeriod
  exact ⟨286+a+b+p*q,fun n s => (late h e u v f n (by omega)).2⟩

theorem aperiodic (b p : Nat) (u : 0<p) : ¬Exterior (Resume.row h) b p := by
  intro f
  obtain ⟨n,l⟩ := finiteBands h u f
  exact l n (Nat.le_refl _) (limit h n)

theorem infinite (m : Nat) : ¬Post.finite (Resume.row h) m := by
  rintro ⟨b,p,u,_,f⟩
  exact aperiodic h b p u f

theorem concrete (p b : Nat) (u : 0<p) :
    ∃n i,i+↑p< -(b:Int) ∧ location (Resume.log h n)-↑(Resume.log h n).date≤i ∧
      Resume.row h i≠Resume.row h (i+↑p) := by
  obtain ⟨a,q,v,e⟩ := controlPeriod
  let n := 286+a+b+p*q
  have z := bounds h n
  obtain ⟨i,l,r,g⟩ := forced e u v (d:=Resume.log h n) (by unfold n at *;omega)
    (check (limit h n) (by unfold n at *;omega))
  refine ⟨n,i,?_,l,g⟩
  rw [site] at r
  have s := range.2
  unfold n at *
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Seam
