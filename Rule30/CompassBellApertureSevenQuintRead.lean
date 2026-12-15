import Rule30.CompassBellApertureSevenQuintLaunch

namespace Rule30.Watched.Control.Seven.Edge.Quint
open FeedRail

def periods (a b : Bool) := if !a && !b then 2 else 1

def ticks (a b : Bool) :=
  if a then if b then 25 else 53 else if b then 32 else 39

theorem sliced (a b : Bool) :
    periods a b≤2 ∧ 7*rounds a b false+ticks a b=18+70*(pad false+periods a b) ∧
    sliceCheck (periods a b) (ticks a b) (span (pair a b)) (word (pair a b))=true := by
  cases a <;> cases b <;> decide +kernel

theorem blank : Prefix (wall 4) (span 4) (word 4) := by
  have e : ∀ i : Fin (span 4),wall 4 (1+↑i.val)=(word 4).testBit i.val := by decide +kernel
  exact fun j u => e ⟨j,u⟩

theorem untouched {s : Row} {t : Nat} (h : Stable s) (e : t%7=4)
    (q : ∀ i<t,¬alarm.fires (run s i)) : Prefix (run (shift (15*2) s) t) (span 4) (word 4) := by
  intro i u
  have l : span 4=28 := by decide
  rw [moved,shift,Duet.Loop.naturalLeft h q _ (by omega),←blank i u,wall,wall,e,
    show (1+↑i-↑(15*2:Nat):Int)%15=(1+↑i)%15 by omega]

variable {N : Nat}

theorem quiet (u : 22≤N) (a b z : Bool) :
    ∀ i<time N,¬alarm.fires (run (flight N a b z) i) := by
  obtain ⟨l,v,_⟩ := times a b z
  intro i h
  exact (natural a b z (N:=N) (by omega)).2 i (by unfold time at h;unfold arrival;omega)

theorem information (u : 24≤N) (a b z : Bool) :
    Prefix (run (flight N a b z) (time N)) (span (label a b z)) (word (label a b z)) := by
  cases z
  · obtain ⟨v,w,c⟩ := sliced a b
    have l : pad false=6 := rfl
    let k := N-pad false-periods a b
    have h := transit (ready (N:=pad false) (a:=a) (b:=b) (z:=false) (Nat.le_refl _))
      (valid a b false) k (periods a b)
    rw [←shiftFlight,show pad false+(k+periods a b)=N by unfold k;omega] at h
    have e : time N=7*rounds a b false+70*k+ticks a b := by unfold time k;omega
    have q := quiet (N:=N) (by omega) a b false
    rw [e] at q ⊢
    exact h.slice q c
  have v : 158<delay a b true := by cases a <;> cases b <;> decide
  have q (i : Nat) (l : i<time N) : ¬alarm.fires (run (flight (N-2) a b true) i) :=
    (natural a b true (N:=N-2) (by change 22≤_;omega)).2 i
      (by unfold time at l;unfold arrival;omega)
  have g := untouched (ready (by change 22≤N-2;omega)) (by unfold time;omega) q
  rw [←shiftFlight,Nat.sub_add_cancel (by omega)] at g
  exact g

end Rule30.Watched.Control.Seven.Edge.Quint
