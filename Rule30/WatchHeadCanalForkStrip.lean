import Rule30.WatchHeadCanalForkStart

/-! A family of common western half-lines. At the comparison
tick, each trajectory is recognized at its own first intact
station. The upper word is allowed to differ completely. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
open Fast (Top)
open Watched.Control.Motion.Vault (Ray.walk)

def place (n k : Nat) := site (8192+n-k)
def span (k : Nat) := 14585-41*k
def edit (n : Nat) (a b : Bool) (t j : Nat) :=
  flip (run (board n a b) t) (root n+↑j+↑t)
def updated (a b : Bool) (t j : Nat) := Ray.walk (whole a b) t ^^^ 2^(14600+j)
def Reached (n : Nat) (x : Row) (z : Nat) :=
  (∀ i<endAt n, x i=run (setup n) 7090 i) ∧ Top x (endAt n) z

variable (n : Nat) (a b : Bool)

theorem together (i : Int) (h : i<endAt n) :
    run (board n a b) 7090 i=run (setup n) 7090 i := by
  apply light_cone
  intro j _ u
  unfold endAt at h
  exact fixed n a b j (by unfold root;omega) (by unfold root;omega)

theorem output :
    Reached n (run (board n a b) 7090) (Ray.walk (whole a b) 7090) := by
  refine ⟨together n a b,?_⟩
  rw [←date]
  exact advance (allBits n a b) 7090

theorem changed {t u : Nat} (j : Nat) (h : t+u=7090) :
    Reached n (run (edit n a b t j) u) (Ray.walk (updated a b t j) u) := by
  constructor
  · intro i l
    rw [←together n a b i l,←h,run_add]
    apply light_cone
    intro m _ r
    unfold endAt at l
    rw [edit,flip,trial,if_neg (by unfold root;omega)]
  have p := switch (advance (allBits n a b) t) (14600+j)
  rw [show start n+↑t+↑(14600+j:Nat)=root n+↑j+↑t by unfold start;omega] at p
  have q := advance p u
  rw [show start n+↑t+↑u=start n+↑(7090:Nat) by omega,date] at q
  exact q

theorem positions (k : Nat) (h : k≤229) :
    place n k=station n-41*↑k ∧ endAt n+↑(span k)=place n k+1 := by
  unfold endAt place station site span
  omega

theorem westward {x : Row} {s : Int} {t : Nat} (h : Lower x s t) (k : Nat) :
    Lower x (s-41*↑k) (t+k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [show s-41*↑(k+1:Nat)=s-41*↑k-41 by omega,←Nat.add_assoc]
    exact ih.west

theorem intact {k : Nat} (w : k≤229) :
    Lower (run (setup n) 7090) (place n k) k := by
  rw [(positions n k w).1]
  simpa using westward (active n) k

variable {n : Nat} {x : Row} {z k : Nat}

theorem Reached.cut (h : Reached n x z) (w : k≤229)
    (e : z%2^(span k)=target%2^(span k)) :
    x=lay (place n k) k (z >>> span k) := by
  have p := (positions n k w).2
  funext i
  by_cases l : i≤place n k
  · have o : run (setup n) 7090 i=lay (place n k) k (z >>> span k) i := by
      rw [show i=place n k-↑(place n k-i).toNat by omega,intact _ w,lower]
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
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=place n k+1+↑j :=
    ⟨(i-place n k-1).toNat,by omega⟩
  rw [upper,←p,h.2.higher]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Fork
