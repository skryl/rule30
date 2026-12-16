import Rule30.DoubleRelayBobbinTrackQuietAnchorBisectGate

/-! Every query reads one finite cube of the fixed dimension.
No oracle values on other word lengths are required. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis (Paint Sweep Anti side mass edges major minority)
open Square
open TrackReturn (bisect finds)
set_option Elab.async false

def Same (n : Nat) (u v : Paint) := ∀w : Word,w.length=n+2 → u w=v w

theorem size (w : Word) (b : Bool) (j : Nat) :
    (Axis.put b j w).length=w.length+1 := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih => cases w <;> simp [Axis.put,ih]

variable {n i : Nat} {f g : Nat → Paint}

theorem derivative {u v : Paint} (h : Same n u v) (j : Nat) :
    mass (n+1) (slope u j)=mass (n+1) (slope v j) := by
  apply equalMass
  intro w l
  simp only [slope,Axis.cross,Axis.axis]
  rw [h _ (by rw [size,l]),h _ (by rw [size,l])]

theorem origin (h : Same n (f 0) (g 0)) : slopes n f=slopes n g := by
  funext j
  rw [slopes,slopes,tilt,tilt,derivative h]

theorem localTest (h : Same n (f 0) (g 0)) (s : Same n (f i) (g i)) :
    verify n f i=verify n g i := by
  rw [verify,verify,origin h]
  apply congrArg (List.all (List.range (n+1)))
  funext j
  simp only [few,tilt,derivative s]

theorem localBit (h : Same n (f 0) (g 0)) (s : Same n (f i) (g i)) :
    signal n f i=signal n g i := by
  rw [signal,signal,origin h,tilt,tilt]
  have e : mass (n+1) (residual (f i) (slopes n g))=
      mass (n+1) (residual (g i) (slopes n g)) := by
    apply equalMass
    intro w l
    simp only [residual,Axis.cross,side]
    rw [s _ (by rw [List.length_cons,l])]
  rw [e]

theorem sameLabels {u v : Paint} (h : Same n u v) (j k : Nat) (a b : Bool) :
    labels n u j k a b=labels n v j k a b := by
  unfold labels
  apply List.filter_congr
  intro w l
  have e (x y : Bool) : u (vector j k w x y)=v (vector j k w x y) :=
    h _ (by rw [vector,size,size,(Axis.mem _ _).mp l])
  simp only [matchAt,e]

theorem localGate {u v : Paint} (h : Same n u v) :
    good n u=good n v ∧ gate n u=gate n v := by
  have e : accept n u=accept n v := by
    funext j
    simp only [accept,sameLabels h]
  rw [good,good,gate,gate,e]
  exact ⟨rfl,rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Bisect
