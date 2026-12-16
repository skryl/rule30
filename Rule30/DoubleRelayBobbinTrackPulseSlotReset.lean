import Rule30.DoubleRelayBobbinTrackPulseSlotPlan
import Rule30.HiddenTileFirCore

/-! Every nine high ticks fix another pair in the alternating
background. A new operation never needs an external reset. -/
namespace Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
open HiddenTile.Fir (view view_run)
set_option Elab.async false

def High (X : Nat → Row) (t k : Nat) :=
  9*k≤t ∧ ∀s,t-9*k≤s → s<t → X s 0=true ∧ X (s+1)=step (X s)

variable {X : Nat → Row} {t n : Nat}

private theorem pair (g : High X t (n+1)) (h : ∀s,t-9≤s → s<t → X s (2*n)=true) :
    X t (2*n+1)=false ∧ X t (2*n+2)=true := by
  obtain ⟨l,m⟩ := g
  have z (i : Nat) (q : i≤9) :
      run (view (X (t-9)) (2*n)) i=view (X (t-9+i)) (2*n) := by
    rw [view_run]
    apply congrArg (fun y => view y (2*n))
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [run,Nat.add_succ,(m _ (by omega) (by omega)).2,ih (by omega)]
  have e := (Plan.ordinary rest (view (X (t-9)) (2*n))).reset (j:=0)
    (by
      intro i _ r
      rw [z i (by omega),view,Int.add_zero]
      exact h _ (by omega) (by omega))
    (fun i _ _ => unoccupied i)
  rw [show 0+9=9 by decide,z _ (by decide),Nat.sub_add_cancel (by omega)] at e
  exact e

theorem freeze (g : High X t (n+1)) :
    X t (2*n+1)=false ∧ X t (2*n+2)=true := by
  induction n generalizing t with
  | zero =>
    apply pair g
    intro s l r
    simpa using (g.2 s (by omega) r).1
  | succ n ih =>
    apply pair g
    intro s l r
    have a := g.1
    have p := ih (t:=s) ⟨by omega,fun u v w => g.2 u (by omega) (by omega)⟩
    rw [show (2*(↑(n+1:Nat)):Int)=2*n+2 by omega]
    exact p.2

def seed := 2*((2^90-1)/3)

theorem fresh (g : High X t 45) : Packet.Has (X t) 1 90 seed := by
  have f (k : Nat) (e : k<45) := freeze (t:=t) (n:=k)
    (show High X t (k+1) from ⟨by have := g.1;omega,
      fun s l r => g.2 s (by omega) r⟩)
  intro i l
  rw [show seed.testBit i=decide (i%2=1) from
    (by decide +kernel : ∀j : Fin 90,seed.testBit j.val=decide (j.val%2=1)) ⟨i,l⟩]
  have p := f (i/2) (by omega)
  by_cases h : i%2=1
  · rw [decide_eq_true h,show (1:Int)+i=2*↑(i/2)+2 by omega,p.2]
  rw [decide_eq_false h,show (1:Int)+i=2*↑(i/2)+1 by omega,p.1]

end Rule30.DoubleRelay.Bobbin.Track.PulseGap.Slot
