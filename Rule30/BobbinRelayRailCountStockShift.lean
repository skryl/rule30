import Rule30.BobbinRelayRailCountAlign
import Rule30.BobbinRelayRailCountFeed

/-! Reference motion on the unmodified 14-cell periodic tail.
Four rays compensate one scan. Twenty-eight rays add one count.
These identities will also constrain arbitrary replacement words. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force
open RingScan Carry Shadow.Control
set_option Elab.async false
set_option maxHeartbeats 1000000

variable {x y : Tape} {a w l k i j : Nat}

theorem extend (h : Holds x a i) (s : Tape) : Ready (Rec.concat x a s) a i s := by
  refine ⟨?_,Rec.tail _ _ _⟩
  have q : ∀j<a,Rec.concat x a s j=x j := fun j u => if_pos u
  rw [Holds,launch (x:=Rec.concat x a s) q,←launch (x:=x) (fun _ _ => rfl : ∀j<a,x j=x j)]
  exact h

theorem earlyStock : fill cold (Rec.concat high 4 stock)=stock := by
  apply agree (fillRepeats (joinRepeats (repeating 0xc3d) high 4) cold) (repeating 0xc3d)
  decide +kernel

theorem atOne (h : Ready x a i stock) : Ready (scan x) (a+4) i stock := by
  have r : trace x a 1=[cold] := by
    exact congrArg (fun t => [t]) (digitAt (hasPulse h.profile).1 0 (by decide))
  have p := restore (s:=Rec.concat high 4 stock) [cold] r
    (show drop x a=fillTrace [cold] (Rec.concat high 4 stock) from h.tail.trans earlyStock.symm)
  change drop (scan x) a=Rec.concat high 4 stock at p
  have b : trace (scan x) a (7*i+7)=body i := by
    have g := h.profile
    rw [Holds,show length i=1+(7*i+7) by unfold length;omega,join,r,mark] at g
    change [cold] ++ trace (scan x) a (7*i+7)=[cold] ++ body i at g
    exact (List.append_inj g (by rfl)).2
  exact ⟨recover (fun t u => (congrFun p t).trans (if_pos u)) b,
    by rw [Rec.split,p,Rec.tail]⟩

theorem travel (h : Ready x a i stock) (k : Nat) :
    Ready (passes x k) (a+4*k) i stock := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show a+4*(k+1)=a+4*k+4 by omega];exact atOne ih

theorem ordinary (h : Ready x a i stock) (k : Nat) (r : k/7≤i) :
    Ready (passes x k) (a+4*(k%7)) (i-k/7) stock := by
  have q := travel (fall h (k/7) r) (k%7)
  rwa [←passes_add,show 7*(k/7)+k%7=k by omega] at q

theorem extra : Rec.concat wave28 28 stock=stock := by
  apply agree (joinRepeats (repeating 0xc3d) wave28 28) (repeating 0xc3d)
  decide +kernel

theorem along (h : Ready x a i stock) (r : Nat) :
    Ready x (a+28*r) (i+r) stock := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rw [show a+28*(r+1)=a+28*r+28 by omega]
    exact append (s:=stock) (by rw [extra];exact ih)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Force
