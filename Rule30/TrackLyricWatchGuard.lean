import Rule30.TrackLyricWatchQueue
import Rule30.PentaTollEastStrikeGridFifoGuard

/-! The guard may delay the first enabled pickup by any number of
slot pairs. Every idle lookup within the second block of the west
depends on three upcoming commands, hence on just four finite rows.
A shared low table for these rows is independent even of the delay. -/
namespace Rule30.TrackLyric.WatchGuard
open Penta.Toll.East.StrikeGrid
open Fifo
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1200

def front (r k : Nat) := if k<r then Admission.off else Admission.allow
def west (r : Nat) := Admission.controller.build (front r) 0 3

theorem three (m k : Nat) :
    Admission.controller.build (Guard.plan m) k 3=west (min (2*m-k) 3) := by
  have eq (a : Nat) (h : a<3) : Guard.plan m (k+a)=front (min (2*m-k) 3) a := by
    simp only [Guard.plan,front,show k+a<2*m ↔ a<min (2*m-k) 3 by omega]
  have zero : Guard.plan m k=front (min (2*m-k) 3) 0 := eq 0 (by decide)
  simp only [west,Controller.build,zero,eq 1 (by decide),eq 2 (by decide),
    Nat.zero_add,Nat.add_zero,show (1:Nat)+1=2 by decide,show k+1+1=k+2 by omega]

theorem zone (m k : Nat) (u : Word) (d i : Nat) (e : d<524288) (a : i<524288) :
    run ((Guard.install m).row u) (524288*k+d) (-524288-i)=
      run (west (min (2*m-k) 3)) d (-524288-i) := by
  rw [run_add,←three]
  apply light_cone
  intro j l h
  have p := (Admission.runs (Admission.seed (Guard.repeats m) u) k).base j (by omega)
  exact p.trans (Admission.controller.stock (Guard.plan m) k 3 j (by omega) (by omega))

abbrev Table := Vector Nat 524288

def Certified (a : Table) :=
  ∀d : Fin 524288,a[d.val]<524288 ∧
    ∀r : Nat,r≤3 → run (west r) d.val (-524288-a[d.val])=false

def site (a : Table) (t : Nat) : Int :=
  if t%524288=69556 then -8 else -524288-a[t%524288]'(Nat.mod_lt _ (by decide))

variable {a : Table}

theorem idle (h : Certified a) (m : Nat) (u : Word) (t : Nat) (e : t%524288≠69556) :
    run ((Guard.install m).row u) t (site a t)=false := by
  have l := Nat.mod_lt t (show 0<524288 by decide)
  obtain ⟨b,c⟩ := h ⟨_,l⟩
  have r := zone m (t/524288) u _ _ l b
  rw [Nat.div_add_mod] at r
  rw [site,if_neg e,r]
  exact c _ (Nat.min_le_right _ _)

theorem pulse (h : Certified a) (m : Nat) (u : Word) (t : Nat) :
    let x := (Guard.install m).row u
    run x t (site a t)=true ↔ ∃k,t=524288*k+69556 ∧ Admission.word (Guard.plan m) x k=[] := by
  dsimp only
  have z (k : Nat) : run ((Guard.install m).row u) (524288*k+69556) (-8)=true ↔
      Admission.word (Guard.plan m) ((Guard.install m).row u) k=[] := by
    rw [Guard.install,(Admission.readings (Guard.repeats m) u k).1,Admission.word]
    exact (Drain.layout _ false).2.2
  constructor
  · intro y
    by_cases e : t%524288=69556
    · rw [site,if_pos e] at y
      exact ⟨t/524288,by omega,(z _).mp (by rwa [show 524288*(t/524288)+69556=t by omega])⟩
    exact False.elim (Bool.false_ne_true ((idle h m u t e).symm.trans y))
  rintro ⟨k,rfl,q⟩
  rw [site,if_pos (by omega),z]
  exact q

theorem delayed (h : Certified a) (m : Nat) (u : Word) (t : Nat) :
    run ((Guard.install m).row u) t (site a t)=true ↔
      ∃s,t=Guard.elapsed m+s ∧ run (Drain.install.row (Guard.residual m u)) s (Watch.atTick s)=true := by
  have same := Guard.restart m u
  refine (pulse h m u t).trans ?_
  constructor
  · rintro ⟨k,d,q⟩
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Guard.active q))
    refine ⟨524288*j+69556,by unfold Guard.elapsed;omega,(Watch.pulse _ _).mpr ⟨j,rfl,?_⟩⟩
    rw [Admission.word,Guard.shift,same] at q
    exact q
  rintro ⟨s,d,p⟩
  obtain ⟨j,e,q⟩ := (Watch.pulse _ _).mp p
  refine ⟨2*m+j,by unfold Guard.elapsed at d;omega,?_⟩
  rw [Admission.word,Guard.shift,same]
  exact q

theorem late (h : Certified a) (m : Nat) (u : Word) (cut : Nat) :
    (∃t,cut≤t ∧ run ((Guard.install m).row u) t (site a t)=true) ↔
      ∃k,queue (Drain.install.row (Guard.residual m u)) k=[] := by
  constructor
  · rintro ⟨t,_,z⟩
    obtain ⟨s,_,p⟩ := (delayed h m u t).mp z
    exact (Watch.late _ 0).mp ⟨s,Nat.zero_le _,p⟩
  intro q
  obtain ⟨s,l,z⟩ := (Watch.late _ cut).mpr q
  exact ⟨Guard.elapsed m+s,by omega,(delayed h m u _).mpr ⟨s,rfl,z⟩⟩

theorem cm2 (h : Certified a) (m : Nat) (p : Two.CM.Table) (s : Two.CM.State)
    (aux : Word → Word)
    (r : Bridge.Delivery DoubleRelay.Bobbin.Track.Latch.Fixed.program (Sender.input p s)
      (run ((Guard.mounted m aux).row (Sender.input p s)) (Guard.elapsed m))) (cut : Nat) :
    (∃t,cut≤t ∧ run ((Guard.mounted m aux).row (Sender.input p s)) t (site a t)=true) ↔
      Two.CM.Terminates p s := by
  have e := DoubleRelay.Bobbin.Track.Latch.Fixed.correct (Two.CM.program p) (Two.CM.start p s)
  rw [Guard.mounted,Release.mountRow] at r ⊢
  rw [Guard.restart] at r
  exact (late h m _ cut).trans ((Bridge.empty e r).trans
    ((Two.CM.correct p s).trans (Two.CM.partialRun p s)))

end Rule30.TrackLyric.WatchGuard
