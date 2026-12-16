import Rule30.DoubleRelayBobbinTrackQuietRelayHead

/-! A waiting western receiver, posed at an arbitrary even absolute
tick. No geometry depends on the value of the incoming head. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay.Meet
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Solo
open Spare (atRay duration)
set_option Elab.async false

def ray (d n i : Nat) := Spare.ray (depth d+i) n i
def wall (d n i : Nat) := run (Spare.plate (depth d+i) n) (2*i)
def endTick (d i : Nat) := duration (depth d+i)

theorem time (d i : Nat) : 2*i+duration (depth d)=endTick d i := by
  unfold endTick duration;omega

theorem atEnd (d n i : Nat) :
    ray d n i+↑(duration (depth d))=Gate.port (endTick d i) n := by
  unfold ray Spare.ray Spare.entry Gate.entry endTick duration
  omega

theorem fixed (d n i : Nat) (r : Int) (l : 0≤r) :
    wall d n i (ray d n i+r)=decide (r=0) := Spare.pin _ _ _ _ l

structure Window (x : Row) (d n i : Nat) (v : Bool) : Prop where
  west : ∀j : Int,j<0 → x (ray d n i+j)=wall d n i (ray d n i+j)
  shield : ∀s<duration (depth d),
    (atRay x (ray d n i) s 0 || atRay x (ray d n i) s 1)=true ∧
    (s%2=0 → atRay x (ray d n i) s 0=true)
  data : atRay x (ray d n i) (duration (depth d)) 0= !v

variable {x : Row} {d n i : Nat} {v b : Bool}

theorem Head.window (h : Head x (ray d n i) d b)
    (w : ∀j : Int,j<0 → x (ray d n i+j)=wall d n i (ray d n i+j)) :
    Window x d n i (accept d b) := ⟨w,h.valid,h.read⟩

theorem Window.lower (h : Window x d n i v) (s : Nat) (l : s≤duration (depth d))
    (j : Int) (lt : j<0) :
    atRay x (ray d n i) s j=atRay (Spare.plate (depth d+i) n)
      (Spare.entry (depth d+i) n) (2*i+s) j := by
  induction s generalizing j with
  | zero => simpa [atRay,run] using h.west _ lt
  | succ s ih =>
    have a := h.shield s (by omega)
    have w := Spare.guard (depth d+i) n (2*i+s) (by unfold duration at *;omega)
    rw [Spare.next s,←Nat.add_assoc,Spare.next (x:=Spare.plate _ n) (2*i+s),ih (by omega) j lt]
    rcases (show j= -1 ∨ j= -2 ∨ j< -2 by omega) with rfl|rfl|g
    · rw [show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,
        localRule,localRule,a.1,Spare.pin _ _ _ 0 (by decide)]
      simp
    · rw [show (-2:Int)+1= -1 by decide,show (-2:Int)+2=0 by decide,
        ih (by omega) _ (by decide),w,Spare.pin _ _ _ 0 (by decide)]
      by_cases e : s%2=0
      · rw [a.2 e];rfl
      rw [decide_eq_true (show (2*i+s)%2=1 by omega)]
      simp [localRule]
    rw [ih (by omega) _ (by omega),ih (by omega) _ (by omega)]

theorem delivery (h : Window (run x (2*i)) d n i v) :
    run x (endTick d i) (Gate.port (endTick d i) n)= !v := by
  have e := h.data
  rw [atRay,Int.add_zero,atEnd,←run_add,time] at e
  exact e

theorem arranged (h : Window (run x (2*i)) d n i v) :
    Gate.stage (endTick d i) n x=x := by
  have g : run (Gate.stage (endTick d i) n x) (endTick d i)=run x (endTick d i) := by
    rw [Gate.restore]
    funext j
    by_cases l : j<Gate.port (endTick d i) n
    · have u := h.lower (duration (depth d)) (Nat.le_refl _) (j-Gate.port (endTick d i) n) (by omega)
      rw [time,atRay,atRay,atEnd,←run_add,time,
        show Gate.port (endTick d i) n+(j-Gate.port (endTick d i) n)=j by omega,
        show Spare.entry (depth d+i) n+↑(endTick d i)+(j-Gate.port (endTick d i) n)=j by
          unfold Spare.entry Gate.entry endTick;omega,
        Spare.plate] at u
      unfold endTick at u l ⊢
      rw [Gate.restore] at u
      rw [u,Gate.dock,Gate.dock,if_pos l,if_pos l]
    exact Gate.fixed _ _ _ _ (by omega)
  apply Classical.byContradiction
  intro ne
  exact run_ne_of_bounded (r:=Gate.entry (endTick d i) n) ne
    (fun j p => Gate.upper _ _ _ _ (by omega)) _ g

theorem output (h : Window (run x (2*i)) d n i v) :
    Spare.Output x (depth d+i) n v := by
  obtain ⟨e,p,q⟩ := (Welcome.selected x (endTick d i) n).2.2
  rw [delivery h,Bool.not_eq_false'] at e
  rw [arranged h] at e p q
  exact ⟨e,fun a => p (e.mpr a),fun u => q (fun f => Bool.false_ne_true (u.symm.trans (e.mp f)))⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Relay.Meet
