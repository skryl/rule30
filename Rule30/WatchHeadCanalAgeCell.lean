import Rule30.WatchHeadCanalAgePair

/-! All western cells agree at the inspection, as do all cells
strictly east of the live site. At earlier ticks a finite inverse
strip below the moving tap can depend on the candidate. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age.Pair
open Compass.Pulse (Word)
open Ruler (frame)
open CTS (Program)
open Latch (Slot)

variable (p : Program) (n : Nat) (w v : Word)

theorem separation (j : Nat) :
    Latch.age j (w++true::v)=Latch.age j (w++false::v)+2^(3*w.length+1) := by
  rw [Latch.age,Latch.age,added,added,body,body,limit,Nat.zero_add,Nat.pow_succ]
  simp [Nat.mul_add,Bool.toNat]
  omega

theorem eastern (r : Nat) :
    let s := unit p n w v.length
    Rightmost (frame (s.row (w++true::v)) ((Latch.train s.z).period*r))
      (frame (s.row (w++false::v)) ((Latch.train s.z).period*r)) s.pin := by
  intro s
  let c := s.clock (w++false::v)
  have h : Rightmost (c.row (r+2^(s.j+1))) (c.row r) s.pin := by
    rw [←s.focus (w++false::v)]
    exact c.front _ _
  have g (i : Int) (l : s.pin≤i) :
      frame (s.row (w++true::v)) ((Latch.train s.z).period*r) i=
      c.row (r+2^(s.j+1)) i := by
    rw [s.high _ _ _ l]
    change _=frame (s.row (w++false::v)) ((Latch.train s.z).period*(r+2^(s.j+1))) i
    rw [s.high _ _ _ l,separation,show 3*w.length=s.j from rfl,
      Nat.add_right_comm _ _ r,Nat.add_assoc]
  exact ⟨fun q => h.1 ((g _ (Int.le_refl _)).symm.trans q),
    fun i hi => (g i (by omega)).trans (h.2 _ hi)⟩

theorem initial :
    let s := unit p n w v.length
    (∀ i≤site n, s.row (w++true::v) i=s.row (w++false::v) i) ∧
    Rightmost (s.row (w++true::v)) (s.row (w++false::v)) s.pin := by
  intro s
  refine ⟨?_,?_⟩
  · intro i h
    rw [show i=site s.n-↑(site s.n-i).toNat by change i=site n-↑(site n-i).toNat;omega,
      s.back,s.back]
  have q := eastern p n w v 0
  simpa only [Nat.mul_zero,Ruler.origin] using q

theorem oneCell :
    let s := unit p n w v.length
    run (s.row (w++true::v)) s.time=flip (run (s.row (w++false::v)) s.time) (s.base+31) := by
  intro s
  have t := Latch.mounted (s.source (w++true::v)) s.time s.n
  have f := Latch.mounted (s.source (w++false::v)) s.time s.n
  have h : Rightmost (frame (s.row (w++true::v)) s.time)
      (frame (s.row (w++false::v)) s.time) s.pin := eastern p n w v s.u
  unfold Rightmost frame at h
  rw [show s.pin+↑s.time=s.base+31 by unfold Slot.pin;omega] at h
  funext i
  rw [flip,trial]
  by_cases a : i=s.base+31
  · rw [if_pos a,a]
    exact Bool.eq_not_of_ne h.1
  rw [if_neg a]
  by_cases b : i>s.base+31
  · have g := h.2 (i-↑s.time) (by unfold Slot.pin;omega)
    rwa [Int.sub_add_cancel] at g
  by_cases c : i≤s.base
  · have e := (t.1 (s.base-i).toNat).trans (f.1 (s.base-i).toNat).symm
    have d : Latch.origin s.time s.n-↑(s.base-i).toNat=i := by
      change s.base-↑(s.base-i).toNat=i
      omega
    rwa [d] at e
  let j := (i-s.base-1).toNat
  have e := (t.2.1 j (by unfold j;omega)).symm.trans (f.2.1 j (by unfold j;omega))
  have d : Latch.origin s.time s.n+1+↑j=i := by
    change s.base+1+↑j=i
    unfold j
    omega
  rwa [d] at e

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Age.Pair
