import Rule30.CouplerWicketCommit

/-! One low at a fixed site is necessary and sufficient on
a rearmed gate. No later intervention is needed to report. -/
namespace Rule30.Coupler.Wicket
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot Edge)
open QueueVeto.FuseLine (First live pulse)
open Center.Reverse (word short crop)
open Center (word_bit)
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
set_option Elab.async false
open TrackFront (Reports mark absent)

def Ready (x : Row) (a : Int) :=
  Gate x a ∧ (fire x a ↔ x (a+3)=false) ∧ (fire x a → word x a 6=54)

def Low (x : Row) (a : Int) (k : Nat) := run x (11*k) (a+3)=false
def FirstLow (x : Row) (a : Int) (k : Nat) := Low x a k ∧ ∀m<k,¬Low x a m

variable {x : Row} {a i : Int} {k : Nat}

theorem ready (h : Base x a 2) (z : word x a 4=10) : Ready x a := by
  have r := word_bit x a (show 3<4 by decide)
  rw [z] at r
  have y : x (a+3)=true := r.symm.trans (by decide)
  exact ⟨⟨h,.inr (.inl z)⟩,by simp [fire,z,y],by simp [fire,z]⟩

theorem rearm (h : Ready x a) (w : x (a+3)=true) : Ready (run x 11) a :=
  cycle h.1 (fun p => Bool.false_ne_true ((h.2.1.mp p).symm.trans w))

theorem before (h : Ready x a) (e : ∀m<k,¬Low x a m) : Ready (run x (11*k)) a := by
  induction k with
  | zero => simpa [run]
  | succ k ih =>
    have l := e k (by omega)
    rw [Low] at l
    rw [Nat.mul_succ,run_add]
    exact rearm (ih (fun m p => e m (by omega))) (by cases r : run x (11*k) (a+3) with | true => rfl | false => exact False.elim (l r))

theorem launched (h : Ready x a) (g : FirstLow x a k) :
    word (run x (11*k)) a 6=54 ∧
      Spot (run x (11*k+1)) (2-a+39*↑(11*k+1:Nat)) (a+2) ∧
      mark (run x (11*k+1)) (2-a+39*↑(11*k+1:Nat)) (a+2)=28 := by
  have p := before h g.2
  have l := p.2.1.mpr g.1
  exact ⟨p.2.2 l,commit p.1 l (by omega)⟩

theorem timed (h : Ready x a) (s : i+14≤a) (l : (2-a+i)%13=1) (g : FirstLow x a k) :
    ∃t : Nat,↑t=11*↑k+2*(a-i)+7 ∧ First x i t ∧ live (run x t) i := by
  obtain ⟨_,b,r⟩ := launched h g
  obtain ⟨t,d,u⟩ := TrackFront.timed (spot h.1) s l b (by omega) (by omega)
  exact ⟨t,by omega,u⟩

theorem quiet (h : Ready x a) (w : ∀m,¬Low x a m) (t : Nat) (s : i<a) :
    run x t i=bit (2-a+39*↑t+i) := by
  have g := before h (k:=t/11) (fun m _ => w m)
  have l := hold g.1 (fun y => w _ (g.2.1.mp y)) (t:=t%11) (by omega)
  have r := l.1 i s
  rw [←run_add,show 11*(t/11)+t%11=t by omega] at r
  rw [r]
  apply same
  omega

theorem occurs (h : Ready x a) (s : i+14≤a) :
    Reports x i ↔ ∃k,Low x a k := by
  constructor
  · rintro ⟨t,e⟩
    apply Classical.byContradiction
    intro g
    have z : ∀m,¬Low x a m := fun m v => g ⟨m,v⟩
    apply e
    rw [quiet h z _ (by omega),quiet h z _ (by omega)]
    apply same;omega
  rintro ⟨k,v⟩
  have f : ∃r,FirstLow x a r := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases y : ∃j,j<k ∧ Low x a j
      · obtain ⟨j,l,z⟩ := y
        exact ih j l z
      exact ⟨k,v,fun j l z => y ⟨j,l,z⟩⟩
  obtain ⟨r,p⟩ := f
  obtain ⟨_,q,b⟩ := launched h p
  exact (TrackFront.receiver (spot h.1) s).mpr ⟨_,_,q,by omega⟩

end Rule30.Coupler.Wicket
