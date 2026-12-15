import Rule30.WatchHeadCanalRunwayStart

/-! On the fixed comparison row, extract the full eastern word
from any selected intact station. This handles arbitrary edits at or
above the initial Queue word, translated to the edit time. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
open Fast (Top)
open Compass.Pulse (Word)
open Watched.Control.Motion.Vault (Ray.walk)

def station (n k : Nat) := site (33172+n-k)
def span (k : Nat) := 36143-41*k
def edit (n : Nat) (v : Word) (t j : Nat) :=
  flip (run (place n v) t) (root n+↑j+↑t)
def updated (v : Word) (t j : Nat) := Ray.walk (whole v) t ^^^ 2^(66296+j)
def Reached (n : Nat) (x : Row) (z : Nat) :=
  (∀ i<endAt n, x i=run (setup n initial) 33148 i) ∧ Top x (endAt n) z

variable (n : Nat) (v : Word)

theorem together (i : Int) (h : i<endAt n) :
    run (place n v) 33148 i=run (setup n initial) 33148 i := by
  apply light_cone
  intro j _ u
  unfold endAt at h
  exact western n initial v j (by unfold root;omega)

theorem output :
    Reached n (run (place n v) 33148) (Ray.walk (whole v) 33148) := by
  refine ⟨together n v,?_⟩
  rw [←date]
  exact Fork.advance (allBits n v) 33148

theorem changed {t u : Nat} (j : Nat) (h : t+u=33148) :
    Reached n (run (edit n v t j) u) (Ray.walk (updated v t j) u) := by
  constructor
  · intro i l
    rw [←together n v i l,←h,run_add]
    apply light_cone
    intro m _ r
    unfold endAt at l
    rw [edit,flip,trial,if_neg (by unfold root;omega)]
  have p := Fork.switch (Fork.advance (allBits n v) t) (66296+j)
  rw [show start n+↑t+↑(66296+j:Nat)=root n+↑j+↑t by unfold start;omega] at p
  have q := Fork.advance p u
  rw [show start n+↑t+↑u=start n+↑(33148:Nat) by omega,date] at q
  exact q

theorem positions (k : Nat) (h : k≤19) :
    station n k=wallAt n-41*↑k ∧ endAt n+↑(span k)=station n k+1 := by
  unfold endAt station wallAt site span
  omega

theorem intact {k : Nat} (w : k≤19) :
    Lower (run (setup n initial) 33148) (station n k) (2+k) := by
  rw [(positions n k w).1]
  exact Fork.westward (active n initial) k

variable {n : Nat} {x : Row} {z k : Nat}

theorem Reached.cut (h : Reached n x z) (w : k≤19)
    (e : z%2^(span k)=target%2^(span k)) :
    x=lay (station n k) (2+k) (z >>> span k) := by
  have p := (positions n k w).2
  funext i
  by_cases l : i≤station n k
  · have o : run (setup n initial) 33148 i=lay (station n k) (2+k) (z >>> span k) i := by
      rw [show i=station n k-↑(station n k-i).toNat by omega,intact _ w,lower]
    by_cases u : i<endAt n
    · exact (h.1 i u).trans o
    let j := (i-endAt n).toNat
    have small : j<span k := by unfold j;omega
    have eq := congrArg (fun r => Nat.testBit r j) e
    dsimp only at eq
    rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,decide_eq_true small,
      Bool.true_and,Bool.true_and,←h.2,aligned n j (by unfold span at small;omega),
      show endAt n+↑j=i by unfold j;omega] at eq
    exact eq.trans o
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=station n k+1+↑j :=
    ⟨(i-station n k-1).toNat,by omega⟩
  rw [upper,←p,h.2.higher]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Runway
