import Rule30.LampStopBorrowToggleContactForkRun

/-!
Each successive site on the sign trajectory is live, including
odd ticks between the advertised two-tick visits. Its neighbor
toward the receiver is low, so a one-cell change travels at maximum
speed to the register. All earlier detector samples are preserved.
-/
namespace Rule30.LampStop.Borrow.Toggle.Contact.Fork
open HiddenTile (Strip)
open HiddenTile.Restart (ladder under realized Past)
set_option Elab.async false
set_option maxHeartbeats 10300000
set_option maxRecDepth 12000

open Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
open HiddenTile.Relay (put)

def site (T t : Nat) : Int := 7+↑T-↑t
def altered (x : Row) (T t : Nat) := put (run x t) (site T t) (!(run x t (site T t)))

variable {x z y : Row} {j a : Int} {k t T : Nat} {v b : Bool}

private theorem preceding (h : Duet.Fork.Front x a v) (u : Nat) :
    run x u (a-↑u+7)=false := by
  have d (n : Nat) : BlockCut.Has x a (2*n) 0x13 8 := by
    induction n with
    | zero =>
      intro i l
      exact (h.2 i (by omega)).trans ((by decide : ∀b : Bool,∀i:Fin 8,
        (0x13+256*(!b).toNat).testBit i.val=(0x13:Nat).testBit i.val) v ⟨i,l⟩)
    | succ n ih =>
      rw [Nat.mul_succ]
      intro i l
      exact ((ih.later h.1 2) i l).trans ((by decide +kernel : ∀i:Fin 8,
        (BlockCut.leftIter 0x13 2).testBit i.val=(0x13:Nat).testBit i.val) ⟨i,l⟩)
  rcases show u=2*(u/2) ∨ u=2*(u/2)+1 by omega with f|f
  · have g := d (u/2) 7 (by decide)
    rw [f];exact g
  have g := ((d (u/2)).step h.1) 7 (by decide)
  rw [f];exact g

theorem clear (h : Duet.Fork.Front (run x 8) (rim k-8) v)
    (y : Row) (a : 8≤t) (l : t<Duet.Fork.date k) :
    run (mount x y k) t (site (Duet.Fork.date k) t-1)=false := by
  have g := preceding h (t-8)
  rw [←run_add,Nat.add_sub_of_le a] at g
  rw [visible _ _ _ _ _ (by unfold site;omega),
    show site (Duet.Fork.date k) t-1=rim k-8-↑(t-8:Nat)+7 by unfold site rim;omega,g]

private theorem propagate (d : Nat) (e : ∀i,i<j → z i=x i) (a : z j= !x j)
    (h : ∀u : Nat,u<d → run x u (j-↑u-1)=false) :
    (∀i,i<j-↑d → run z d i=run x d i) ∧ run z d (j-↑d)= !run x d (j-↑d) := by
  induction d with
  | zero => simpa only [Int.natCast_zero,Int.sub_zero,run] using And.intro e a
  | succ d ih =>
    obtain ⟨f,g⟩ := ih (fun u b=>h u (by omega))
    constructor
    · intro i l
      rw [run,run,Rule30.step,Rule30.step,f _ (by omega),f _ (by omega),f _ (by omega)]
    rw [show j-↑(d+1:Nat)=j-↑d-1 by omega,run,run,Rule30.step,Rule30.step,Int.sub_add_cancel,
      f _ (by omega),f _ (by omega),g,h d (by omega),localRule,localRule]
    cases run x d (j-↑d-1-1) <;> cases run x d (j-↑d) <;> rfl

theorem one (x : Row) (T t : Nat) :
    altered x T t (site T t)= !run x t (site T t) ∧
    ∀i,i≠site T t → altered x T t i=run x t i := by
  simp [altered,put]
  intro i l
  exact fun h=>False.elim (l h)

theorem redirect (h : Landed x y b T) (l : t≤T)
    (u : ∀r,t≤r → r<T → run x r (site T r-1)=false) :
    Landed (altered x T t) y (!b) (T-t) := by
  obtain ⟨a,c⟩ := one x T t
  have d (n : Nat) (e : n≤T-t) := propagate n
    (fun i (z : i<site T t)=>c i (by omega)) a (fun r z=>by
      rw [←run_add,show site T t-↑r-1=site T (t+r)-1 by unfold site;omega]
      exact u _ (by omega) (by omega))
  obtain ⟨w,p⟩ := d (T-t) (by omega)
  rw [show site T t-↑(T-t:Nat)=7 by unfold site;omega] at w p
  rw [←run_add,Nat.add_sub_of_le l,h.data] at p
  refine ⟨?_,fun i m=>(w i m).trans ?_,p⟩
  · intro r e g
    apply h.silent (t+r) (by omega)
    rw [Probe.fires,run_add]
    intro i
    rw [←(d r (by omega)).1 _ (by unfold site;omega)]
    exact (Probe.fires _).mp g i
  rw [←run_add,Nat.add_sub_of_le l,h.west _ m]

theorem flipped (e : Center.Edge x (rim k))
    (h : Duet.Fork.Front (run x 8) (rim k-8) v) (y : Row)
    (a : 8≤t) (l : t≤Duet.Fork.date k) :
    Landed (altered (mount x y k) (Duet.Fork.date k) t) y
      (!(Duet.Fork.rotate v k)) (Duet.Fork.date k-t) :=
  redirect (land e h y) l (fun _ b g=>clear h y (by omega) g)

end Rule30.LampStop.Borrow.Toggle.Contact.Fork
