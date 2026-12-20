import Rule30.LampStopBorrowBellEighteenSignal
import Rule30.LampStopBorrowToggleContactForkRay

/-!
A single change to the generated sign at any tick of the flight
reverses every later report. No earlier observation is required,
and the same receiver works with either branch.
-/
namespace Rule30.LampStop.Borrow.Bell.Eighteen.Flight
open Toggle.Contact.Fork (rim site altered one common delivered)
open Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Quart
set_option Elab.async false
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000

variable {x z : Row} {j : Int} {k t T : Nat} {v b : Bool}

theorem clear (h : Duet.Fork.Front (run x 8) (rim k-8) v)
    (a : 8≤t) (l : t<Duet.Fork.date k) :
    run (mount x k) t (site (Duet.Fork.date k) t-1)=false := by
  have q := Toggle.Contact.Fork.clear h x a l
  rw [Toggle.Contact.Fork.visible _ _ _ _ _ (by unfold Toggle.Contact.Fork.site;omega)] at q
  rw [visible _ _ _ _ (by unfold Toggle.Contact.Fork.site;omega)]
  exact q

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


def Sent (x : Row) (b : Bool) (T : Nat) :=
    (∀t,t<T → ¬High (run x t)) ∧
    (∀i,i<7 → run x T i=launchPad i) ∧ run x T 7=b

theorem sent (e : Center.Edge x (rim k))
    (h : Duet.Fork.Front (run x 8) (rim k-8) v) :
    Sent (mount x k) (Duet.Fork.rotate v k) (Duet.Fork.date k) :=
  ⟨quiet e (common e h),west (common e h),(visible _ _ _ _ (by omega)).trans (delivered h)⟩

theorem redirect (h : Sent x b T) (l : t≤T)
    (u : ∀r,t≤r → r<T → run x r (site T r-1)=false) :
    Sent (altered x T t) (!b) (T-t) := by
  obtain ⟨a,c⟩ := Toggle.Contact.Fork.one x T t
  have d (n : Nat) (e : n≤T-t) := propagate n
    (fun i (z : i<site T t)=>c i (by omega)) a (fun r z=>by
      rw [←run_add,show site T t-↑r-1=site T (t+r)-1 by unfold Toggle.Contact.Fork.site;omega]
      exact u _ (by omega) (by omega))
  obtain ⟨w,p⟩ := d (T-t) (by omega)
  rw [show site T t-↑(T-t:Nat)=7 by unfold Toggle.Contact.Fork.site;omega] at w p
  rw [←run_add,Nat.add_sub_of_le l,h.2.2] at p
  refine ⟨?_,fun i m=>(w i m).trans ?_,p⟩
  · intro r e g
    apply h.1 (t+r) (by omega)
    rw [run_add]
    refine ⟨?_,?_⟩
    · intro i f
      rw [←(d r (by omega)).1 _ (by unfold Toggle.Contact.Fork.site;omega)]
      exact g.1 i f
    rw [←(d r (by omega)).1 _ (by unfold Toggle.Contact.Fork.site;omega)]
    exact g.2
  rw [←run_add,Nat.add_sub_of_le l,h.2.1 _ m]

theorem flipped (e : Center.Edge x (rim k))
    (h : Duet.Fork.Front (run x 8) (rim k-8) v)
    (a : 8≤t) (l : t≤Duet.Fork.date k) (s : Nat) :
    High (run (altered (mount x k) (Duet.Fork.date k) t) s) ↔
    (∃n : Nat,t+s=date k+18*n) ∧ Duet.Fork.rotate v k=false := by
  have q := redirect (sent e h) l (fun _ g p=>clear h (by omega) p)
  by_cases u : s<Duet.Fork.date k-t
  · constructor
    · exact fun g=>False.elim (q.1 s u g)
    rintro ⟨⟨n,p⟩,_⟩
    unfold date at p
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show Duet.Fork.date k-t≤s by omega)
  rw [run_add,signal q.2.1 q.2.2,show t+(Duet.Fork.date k-t+r)=Duet.Fork.date k+r by omega]
  simp [date,Nat.add_assoc]

end Rule30.LampStop.Borrow.Bell.Eighteen.Flight
