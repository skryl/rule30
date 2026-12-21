import Rule30.TrackSpoolSpindlePortalShadeHalfRun

/-!
Propagate the first marker disagreement through an arbitrary cleared
prefix. A hot trit makes two adjacent highs. The next trit writes
one bit behind them. The intervening ray is forced low. Both features
move west at one absolute site per tick, irrespective of later traffic.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Shade
namespace Front
variable {x : Tape} {n d j t : Nat} {a : Bool}

def Blank (x : Tape) (n d : Nat) := ∀j<d,x (n+j)=false
def input (a : Bool) : Trace := [hot,if a then warm else cold]

theorem quiet (w : Blank x n d) (l : j<d) (p : 2*t≤j) :
    steps x t (n+j)=false := by
  induction t generalizing j with
  | zero => exact w _ l
  | succ t ih =>
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2≤j)
    rw [Nat.add_comm 2 m,←Nat.add_assoc,steps,push,
      Nat.add_assoc,Nat.add_assoc,ih (by omega) (by omega),ih (by omega) (by omega),
      ih (by omega) (by omega)]
    rfl

theorem tip (h : Future x n (input a)) (w : Blank x n d)
    (b : Nat) (u : b≤1) (l : 2*t+b<d) : steps x (t+1) (n+(2*t+b))=true := by
  induction t with
  | zero =>
    have q := (rawStep h).2
    have z := (rawStep (pushOne h)).2
    have f : b=0 ∨ b=1 := by omega
    rcases f with rfl|rfl
    · change push x n=true
      rw [q,show x n=false from w 0 (by omega)];rfl
    change push x (n+1)=true
    rw [z,w 1 (by omega),show x n=false from w 0 (by omega)];rfl
  | succ t ih =>
    have f := quiet w l (Nat.le_add_right _ b)
    rw [steps,show n+(2*(t+1)+b)=n+(2*t+b)+2 by omega,push,ih (by omega),
      ←show n+(2*(t+1)+b)=n+(2*t+b)+2 by omega,f]
    simp

theorem side (h : Future x n (input a)) (w : Blank x n d)
    (l : 2*t+1<d) : steps x (t+2) (n+(2*t+1))=false := by
  cases t with
  | zero =>
    have e := (rawStep (future_cons.mp (pushOne h)).2).2
    rw [steps]
    change push (push x) (n+1)=false
    rw [←(rawStep h).2] at e
    rw [e,show push x (n+1)=true from tip (t:=0) h w 1 (by decide) l,
      show push x n=true from tip (t:=0) h w 0 (by decide) (by omega)]
    cases a <;> rfl
  | succ t =>
    have u := tip (t:=t+1) h w 1 (by decide) l
    have v := tip (t:=t+1) h w 0 (by decide) (by omega)
    rw [steps,show n+(2*(t+1)+1)=n+(2*t+1)+2 by omega,push,
      ←show n+(2*(t+1)+1)=n+(2*t+1)+2 by omega,u,
      show n+(2*t+1)+1=n+(2*(t+1)+0) by omega,v]
    rfl

theorem travel (h : Future x n (input a)) (w : Blank x n d)
    (l : 2*t<d) : steps x (t+2) (n+2*t)=(!(a ^^ odd t)) := by
  induction t with
  | zero =>
    have e := (rawStep (future_cons.mp h).2).2
    change push (push x) n=_
    rw [e,show push x n=true from tip (t:=0) h w 0 (by decide) (by omega)]
    cases a <;> rfl
  | succ t ih =>
    have u := tip (t:=t+1) h w 0 (by decide) (by omega)
    have f : odd (t+1)=(!odd t) := by
      by_cases l : t%2=1 <;> simp [odd,l,show (t+1)%2=1 ↔ t%2≠1 by omega]
    rw [steps,show n+2*(t+1)=n+2*t+2 by omega,push,
      show n+2*t+2=n+(2*(t+1)+0) by omega,u,
      Nat.add_assoc,side h w (by omega),ih (by omega),f]
    cases a <;> cases odd t <;> rfl

end Front
end Shade

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
