import Rule30.CouplerStripeFlowMergeSteady

/-! An arrival at the next transfer is one tick after the first open
guard. Two dates at one layer keep their order. If no suffix can
reduce their separation, an immediate exit for the later arrival
forces an immediate exit for the earlier one. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
open Switch.Register (right Shared)
open Coupler.Stripe (Alt Gate)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Locked (x : Row) (j i : Int) (t g : Nat) :=
  ∀y,Shared (i+2) y x → ∀n : Nat,date y j i t n+g≤date y j i (t+g) n

variable {x y : Row} {i j r : Int} {t u g n : Nat}

theorem forward {d b : Nat} (p : First x i t d) (q : First x i u b)
    (l : t≤u) : endAt t d≤endAt u b := by
  by_cases z : u+b<t+d
  · have e := p.waiting (u+b-t) (by omega)
    rw [show t+(u+b-t)=u+b by omega,q.openAt] at e
    contradiction
  unfold endAt
  omega

theorem ordered (h : Beacon x j) (l : i+1<j) (e : t≤u) (n : Nat) :
    date x j i t n≤date x j i u n := by
  induction n with
  | zero => exact e
  | succ n ih =>
    rw [nextDate,nextDate x _ _ u]
    exact forward (issued h l t n).toFirst (issued h l u n).toFirst ih

theorem cascade (x : Row) (j i : Int) (t n m : Nat) :
    date x j i t (n+m)=date x j (site i n) (date x j i t n) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [←Nat.add_assoc,date,date,ih,
      show site i (n+m)=site (site i n) m by unfold site;omega]

theorem Locked.tail (p : Locked x j i t g) (s : Shared (i+2) y x)
    (e : date y j i t n=u) (f : date y j i (t+g) n=u+g) :
    Locked y j (site i n) u g := by
  intro z b m
  have c : Shared (i+2) z x := fun r l =>
    (b r (by unfold site;omega)).trans (s r l)
  have v := p z c (n+m)
  rwa [cascade,cascade z j i (t+g),equalDate b j t n (Int.le_refl _),
    equalDate b j (t+g) n (Int.le_refl _),e,f] at v

theorem line (h : Beacon x j) (l : i+1<j)
    (p : Dark x (i+1+↑t) t) (n : Nat) : date x j i t n=t+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have d := (immediate (issued h l t n).toFirst).mpr (by
      rw [ih,right,show site i n+1+↑(t+n:Nat)=i+1+↑t by unfold site;omega]
      exact p _ (by omega))
    rw [nextDate,d,endAt,ih]
    omega

theorem Locked.straight (k : Locked x j i t g) (h : Beacon x j) (l : i+1<j)
    (p : Dark x (i+1+↑(t+g:Nat)) (t+g)) (n : Nat) :
    date x j i t n=t+n := by
  have a := k x (fun _ _ => rfl) n
  rw [line h l p] at a
  have b : t+n≤date x j i t n := by
    clear a
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => have := increasing x j i t n;omega
  omega

theorem Locked.dark (k : Locked x j i t g) (h : Beacon x j) (l : i+1<j)
    (p : Dark x (i+1+↑(t+g:Nat)) (t+g)) : Dark x (i+1+↑t) t := by
  intro u le
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  have d := k.straight h l p (n+1)
  rw [nextDate,endAt,k.straight h l p n] at d
  have f := (immediate (issued h l t n).toFirst).mp (by omega)
  rwa [k.straight h l p n,right,show site i n+1+↑(t+n:Nat)=i+1+↑t by
    unfold site;omega] at f

end Rule30.WriteChain.Select.Bank.Vote.Flow.Merge
