import Rule30.WatchMotion

/-!
A width-independent way to compile shifts interspersed with pulses.
One inverse tick changes the phase of the eventual left wall. Two
inverse ticks restore it, even with arbitrary inserted bits between.
-/
namespace Rule30.Watched.Control.Motion

open Store FeedRail

def Tail (p : Rail) (a : Nat) (odd : Bool) :=
  ∀ i,p (i+a)=ground (if odd then 9 else 0) i

private theorem sync (v : Pair) (i : Nat) :
    pairs (ground 0) v (i+31)=field 9 (i+31) ∧
    pairs (ground 9) v (i+31)=field 8 (i+31) := by
  induction i with
  | zero =>
    rcases v with ⟨a,b⟩
    cases a <;> cases b <;> decide +kernel
  | succ i ih =>
    rw [Nat.succ_add,pairs,ih.1,pairs,ih.2,backward 9 (i+31),backward 8 (i+31),period]
    exact ⟨rfl,rfl⟩

private theorem shifted (i : Nat) : field 8 (i+31)=field 0 i := by
  have s : ∀ k : Fin 10, field (k.val+8) (0+31)=field k.val 0 := by decide +kernel
  have a (j t : Nat) : field (t+8) (j+31)=field t j := by
    induction j generalizing t with
    | zero =>
      have v := s ⟨t%10,by omega⟩
      simp only [field,Nat.mod_mod,show (t%10+8)%10=(t+8)%10 by omega] at v
      exact v
    | succ j ih =>
      rw [Nat.succ_add,backward,backward t j,ih,ground,show t+8+1=t+1+8 by omega,ih]
      rfl
  exact a i 0

variable {p : Rail} {a : Nat} {b : Bool}

theorem Tail.insert (h : Tail p a b) (n z : Nat) :
    Tail (FeedRail.insert n z p) (n+a) b := by
  intro i
  rw [FeedRail.insert,if_neg (by omega),show i+(n+a)-n=i+a by omega,h]

theorem Tail.shove (h : Tail p a b) (c : Bool) :
    Tail (Control.shove p c) ((if b then 31 else 155)+a) (!b) := by
  let v := pairs p (c,false) a
  have t (i : Nat) : pairs p (c,false) (i+a)=pairs (ground (if b then 9 else 0)) v i := by
    induction i with
    | zero => rw [Nat.zero_add];rfl
    | succ i ih => rw [Nat.succ_add,pairs,ih,h,pairs]
  intro i
  rw [Control.shove,←Nat.add_assoc,t]
  cases b
  · rw [if_neg (by decide),if_neg (by decide),
      show i+155=(i+124)+31 by omega,(sync v (i+124)).1,
      show i+124+31=i+155 by omega,field,periodic]
    rfl
  rw [if_pos rfl,if_pos rfl,(sync v i).2,shifted]
  rfl

def parity (cs : Program) := decide (time cs%2=1)
def reach (cs : Program) := width cs+186*(time cs/2)+(if parity cs then 155 else 0)

theorem tail (h : Ground p a) (cs : Program) :
    Tail (compile cs p) (reach cs+a) (parity cs) := by
  induction cs with
  | nil => rw [compile,show reach []=0 from rfl,Nat.zero_add];exact h
  | cons c cs ih =>
    cases c with
    | push n z =>
      rw [compile,Op.rail,show parity (.push n z::cs)=parity cs by simp [parity,time,Op.time],
        show reach (.push n z::cs)=n+reach cs by simp [reach,parity,width,Op.width,time,Op.time];omega,
        Nat.add_assoc]
      exact ih.insert n z
    | pulse c =>
      have a : parity (.pulse c::cs)=(!parity cs) := by
        rcases (show time cs%2=0 ∨ time cs%2=1 by omega) with h|h
        · simp [parity,time,Op.time,h,show (1+time cs)%2=1 by omega]
        simp [parity,time,Op.time,h,show (1+time cs)%2=0 by omega]
      have b : reach (.pulse c::cs)=(if parity cs then 31 else 155)+reach cs := by
        rw [reach,a,reach,width,Op.width,time,Op.time]
        rcases (show time cs%2=0 ∨ time cs%2=1 by omega) with h|h <;>
          simp [parity,h] <;> omega
      rw [compile,Op.rail,b,a,Nat.add_assoc]
      exact ih.shove c

theorem fixed (h : Ground p a) (cs : Program) (even : time cs%2=0) :
    Ground (compile cs p) (width cs+186*(time cs/2)+a) := by
  have t := tail h cs
  rw [reach,parity,even] at t
  simpa [Tail,Ground] using t

end Rule30.Watched.Control.Motion
