import Rule30.TagRelayDial

/-! A finite execution needs only the protected intervals of its own
returns. The observation can start during startup or at the closing
return. Its initial phase, detector word and duration are unknown. -/
namespace Rule30.TagRelay.Dial
open HiddenTile.Holly HiddenTile.Holly.Home

structure Segment (x : Column) (s : Nat → Value) (d n : Nat) : Prop where
  blank : ∀k,k≤n → x (d+(period*k+902))=false
  stock : ∀k,k≤n → ∀u,u≤52117 → x (d+(anchor k+u))=beat (label (s k)) u

def padded (x : Column) (d n : Nat) (t : Nat) :=
  if t<period-d ∨ period*(n+2)+902≤t then x (d+t%period) else x (t-(period-d))

def within (d n z : Nat) := z≤d+period*n+902
def index (d z : Nat) := (z+(period-1292-d))/period

variable {x : Column} {s : Nat → Value} {d n z k : Nat}

private theorem extend (x : Column) (n : Nat) (l : d≤16454) (k : Nat) :
    ∃m,m≤n ∧ ∀u,902≤u → u≤53082 →
      padded x d n (period*k+u)=x (d+(period*m+u)) := by
  by_cases b : k=0 ∨ n+1<k
  · refine ⟨0,by omega,?_⟩
    intro u v w
    rw [padded,if_pos (by unfold period;omega),
      show (period*k+u)%period=period*0+u by unfold period;omega]
  refine ⟨k-1,by omega,?_⟩
  intro u v w
  rw [padded,if_neg (by unfold period;omega)]
  congr 1;unfold period;omega

theorem Segment.protect (g : Segment x s d n) (l : d≤16454) : Protected (padded x d n) := by
  intro k
  obtain ⟨m,w,f⟩ := extend x n l k
  refine ⟨(f _ (by omega) (by omega)).trans (g.blank m w),?_⟩
  intro u h e
  rw [show period*k+902+63+u=period*k+(965+u) by omega,f _ (by omega) (by omega),
    ←Nat.add_assoc (period*m),←anchor,g.stock _ w _ h,beat,if_neg (by omega),beat,if_neg (by omega)]

theorem observation (x : Column) (l : d≤16454) (b : within d n z) :
    read x z=read (padded x d n) (period-d+z) := by
  funext i
  have h := i.isLt
  rw [read,read,padded,if_neg (by unfold within period at *;omega)]
  congr 1;omega

theorem Segment.clock (g : Segment x s d n) (l : d≤16454) (b : within d n z) (u : Nat) :
    agrees (read x z) u ↔ u<period ∧ (period-d+z+u)%period=902 := by
  rw [observation x l b,(g.protect l).clock]

theorem Segment.pulse (g : Segment x s d n) (h : k≤n) :
    x (d+mark k)=decide (s k≠4) := by
  rw [show mark k=anchor k+326 by unfold mark anchor;omega,g.stock _ h _ (by decide)]
  exact (by decide : ∀i : Value,beat (label i) 326=decide (i≠4)) _

theorem Segment.test (g : Segment x s d n) (l : d≤16454) (b : within d n z)
    (a : z≤d+mark k) (h : d+mark k<z+period) :
    high (read x z) ↔ s k=4 := by
  have w : k≤n := by unfold within mark period at *;omega
  rw [observation x l b,(g.protect l).test (k:=k+1) (by unfold mark period at *;omega)
    (by unfold mark period at *;omega),padded,if_neg (by unfold mark period at *;omega),
    show mark (k+1)-(period-d)=d+mark k by unfold mark period at *;omega,g.pulse w]
  simp

theorem here (z : Nat) (l : d≤16454) :
    z≤d+mark (index d z) ∧ d+mark (index d z)<z+period := by
  unfold index mark period;omega

theorem Segment.recover (g : Segment x s d n) (l : d≤16454) (b : within d n z) :
    high (read x z) ↔ s (index d z)=4 :=
  g.test l b (here z l).1 (here z l).2

theorem Segment.unique (g : Segment x s d n) (l : d≤16454) (b : within d n z) :
    ∃p,agrees (read x z) p ∧ ∀u,agrees (read x z) u → u=p := by
  rw [observation x l b];exact (g.protect l).unique _

end Rule30.TagRelay.Dial
