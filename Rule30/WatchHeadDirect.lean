import Rule30.WatchHeadGap

/-!
A long raw gate viewed in the frame moving left at unit speed.
Two adjacent input cells retain their OR until a pulse arrives.
The first cell behind the blank interval can select OR or NOR.
-/
namespace Rule30.Watched.Control.Motion.Head.Gap

open FeedRail Vault

def channel (z : Row) (n : Nat) := ∀ j : Int, -2*↑n≤j → j<0 → z j=false
def far (n : Nat) : Int := -2*↑n-1

theorem step_left (z : Row) (j : Int) :
    frame z 1 1 j=localRule (z (j-2)) (z (j-1)) (z j) := by
  rw [frame,shift,show (1:Nat)=0+1 by rfl,run,run,step,
    show j-↑(0+1:Nat)-1=j-2 by omega,show j-↑(0+1:Nat)+1=j by omega]
  rfl

theorem advances {z : Row} {n : Nat} (h : channel z (n+1)) :
    let w := frame z 1 1
    channel w n ∧ w (far n)=z (far (n+1)) ∧ w 0=z 0 ∧
    w 1=(z 0 || z 1) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro j a b
    rw [step_left,h _ (by omega) (by omega),h _ (by omega) (by omega),
      h _ (by omega) (by omega)]
    rfl
  · rw [step_left,show far n-2=far (n+1) by unfold far;omega,
      h (far n-1) (by unfold far;omega) (by unfold far;omega),
      h (far n) (by unfold far;omega) (by unfold far;omega)]
    simp [localRule]
  · rw [step_left,h _ (by omega) (by omega),h _ (by omega) (by omega)]
    simp [localRule]
  rw [step_left,h _ (by omega) (by omega),show (1:Int)-1=0 by rfl]
  simp [localRule]

theorem waits {z : Row} {n : Nat} (h : channel z n) (t : Nat) (l : t≤n) :
    let w := frame z t t
    channel w (n-t) ∧ w (far (n-t))=z (far n) ∧ w 0=z 0 ∧
    (w 0 || w 1)=(z 0 || z 1) := by
  induction t with
  | zero => rw [Vault.reset];exact ⟨h,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨c,p,a,e⟩ := ih (by omega)
    rw [show n-t=n-(t+1)+1 by omega] at c p
    obtain ⟨f,g,k,v⟩ := advances c
    rw [←Vault.frames]
    refine ⟨f,g.trans p,k.trans a,?_⟩
    rw [v,k,←e]
    cases frame z t t 0 <;> simp

theorem formula {z : Row} {n : Nat} (h : channel z n) :
    frame z (n+1) (n+1) 1=localRule (z (far n)) (z 0) (z 1) := by
  obtain ⟨_,p,_,e⟩ := waits h n (Nat.le_refl _)
  rw [Nat.sub_self] at p
  rw [←Vault.frames,step_left,show (1:Int)-2=far 0 by decide,show (1:Int)-1=0 by rfl,
    p,localRule,e]
  rfl

private theorem front (n : Nat) (p : Rail) : Ray.wire 0 n p 0=p 0 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have z : Ray.walk 0 n=0 := by
      clear ih p
      induction n with
      | zero => rfl
      | succ n ih => rw [Ray.walk,ih];rfl
    rw [Ray.wire,ih,z]
    change localRule (p 0) false false=_
    simp [localRule]

theorem ready (n : Nat) (a : Bool) (p : Rail) (x : Nat) :
    let z := build (controller n a p) x
    channel z n ∧ z (far n)=true ∧ z 0=a ∧ z 1=x.testBit 0 := by
  dsimp only
  refine ⟨?_,?_,?_,Control.edge _ _⟩
  · intro j l u
    rw [build,if_pos (by omega),controller,FeedRail.insert,if_neg (by omega),
      FeedRail.insert,if_pos (by omega)]
    simp
  · rw [build,if_pos (by unfold far;omega),controller,FeedRail.insert,
      if_neg (by unfold far;omega),FeedRail.insert,if_neg (by unfold far;omega),
      show (-(far n)).toNat-1-2*n=0 by unfold far;omega,front,Control.head]
  rw [Control.center,controller,FeedRail.insert,if_pos (by decide)]
  cases a <;> rfl

end Rule30.Watched.Control.Motion.Head.Gap
