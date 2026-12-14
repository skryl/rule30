import Rule30.WatchBanks

/-!
One decoder routes the computed pair onto two independently
addressable lanes. Every complete pass changes the selected lane
and leaves the other lane at one. This recurs for any finite delay.
-/
namespace Rule30.Watched.Control.Store.Banks

open Replay.Dual (reference setup origin prepare)

def switch : List Nat :=
  packet .clear++[12,13,7,8,11,9,7,8,10,13,11,11,13,8,8,10,7,5,11,6,3,6,5,6]++
    List.replicate 17 3

def splitWord (w : Nat) := feed (plan switch) (w <<< 1)

def begin (a b : Bool) (cs : List Nat) (w : Nat) :=
  input (setup a b++(switch++cs)) w

def routed (a b : Bool) (w : Nat) := splitWord (origin a b w)

theorem duration : (plan switch).length=400 := by decide +kernel

set_option maxRecDepth 4000 in
private theorem quiet : ∀ q m : Bool, Replay.legal switch (reference q m)=true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem data : ∀ q m : Bool,
    payload m (feed (plan switch) (reference q m))=q := by decide +kernel

set_option maxRecDepth 4000 in
private theorem lock : ∀ q m : Bool,
    feed (plan switch) (reference q m)%2^(width m)∈roots m := by decide +kernel

theorem send {w : Nat} {q m : Bool} (h : Replay.Dual.Pair w q m) (cs : List Nat) :
    Tagged (splitWord w) m q ∧
    Gap (input (switch++cs) w) 400 (launch cs (splitWord w)) := by
  have z : Match (w <<< 1) (reference q m) (216+(plan switch).length) := by
    rw [duration]
    exact h
  have i := quiet q m
  have j := lock q m
  have k := data q m
  obtain ⟨u,v⟩ := Replay.transfer switch z
  have t := Replay.execute switch cs (w <<< 1) (u.trans i)
  rw [duration] at t
  exact ⟨Tagged.of_match ⟨j,k⟩ v (by have := lower m;omega),t⟩

theorem enter (a b : Bool) (cs : List Nat) (w : Nat) :
    Tagged (routed a b w) (!a) (a ^^ b) ∧
    Gap (begin a b cs w) 6000 (launch cs (routed a b w)) := by
  obtain ⟨u,v⟩ := prepare a b (switch++cs) w
  obtain ⟨j,k⟩ := send u cs
  exact ⟨j,v.trans k⟩

def later (x n : Nat) := iterateSource (act 3) x (2*n)

variable {x : Nat} {m q : Bool}

theorem Tagged.delay (h : Tagged x m q) (n : Nat) (cs : List Nat) :
    Tagged (later x n) m q ∧
    Gap (launch (hold (2*n) cs) x) (8*n) (launch cs (later x n)) := by
  induction n generalizing x with
  | zero => exact ⟨h,Gap.refl _⟩
  | succ n ih =>
    have z : Tagged (act 3 (act 3 x)) m q := by simpa using h.step.step
    obtain ⟨a,b⟩ := ih z
    have k := h.advance (3::hold (2*n) cs)
    have j := h.step.advance (hold (2*n) cs)
    rw [show 2*(n+1)=2*n+1+1 by omega,hold_succ,hold_succ,
      show 8*(n+1)=4+4+8*n by omega]
    refine ⟨?_,?_⟩
    · rw [later,show 2*(n+1)=2*n+1+1 by omega,iterateSource,iterateSource]
      exact a
    rw [later,show 2*(n+1)=2*n+1+1 by omega,iterateSource,iterateSource]
    exact (k.trans j).trans b

/-- Sites three and eight are the lanes. Site seven selects which
of them toggles. Samples are one tick after pass boundaries. -/
def showLanes (s : Row) (m u : Bool) := s 7=m ∧ s 3=(m || u) ∧ s 8=(!m || u)

theorem Tagged.alternate (h : Tagged x m q) (cs : List Nat) :
    let s := launch (3::3::cs) x
    s 5=m ∧ showLanes (run s 1) m (!q) ∧ showLanes (run s 5) m q := by
  obtain ⟨a,b⟩ := h.snapshot (3::cs)
  refine ⟨a,b,?_⟩
  dsimp only
  rw [show 5=4+1 by decide,run_add,(h.advance (3::cs)).eq]
  have c := (h.step.snapshot cs).2
  rw [Bool.not_not] at c
  exact c

theorem toggles (a b : Bool) (w n : Nat) (cs : List Nat) :
    let s := begin a b (hold (2*n+2) cs) w
    run s (6000+8*n) 5=(!a) ∧
    showLanes (run s (6000+8*n+1)) (!a) (!(a ^^ b)) ∧
    showLanes (run s (6000+8*n+5)) (!a) (a ^^ b) := by
  obtain ⟨h,k⟩ := enter a b (hold (2*n) (3::3::cs)) w
  obtain ⟨t,j⟩ := h.delay n (3::3::cs)
  have z := k.trans j
  dsimp only
  rw [show hold (2*n+2) cs=hold (2*n) (3::3::cs) by rw [hold_last,hold_last],
    run_add _ (6000+8*n) 1,run_add _ (6000+8*n) 5,z.eq]
  exact t.alternate cs

end Rule30.Watched.Control.Store.Banks
