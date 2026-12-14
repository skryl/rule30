import Rule30.WatchUnaryFlip

/-!
A causal check on a selected lane. If the two predicates agree,
one change at site 2 or 16 reverses the first-report decision.
It may be made arbitrarily late, and the later wait is arbitrary.
-/
namespace Rule30.Watched.Control.Edge.Policy

open Store
open Store.Banks (Tagged)
open Gates (Op result)

def lastCommands := release++train [.clear] finalTest

private theorem ending {y : Nat} {m q : Bool} (e : Tagged y m q) (n : Nat) :
    let s := launch (hold (2*n) lastCommands) (begin y m)
    if q then First s (8*n+span m) else ¬alarm.eventually s := by
  obtain ⟨a,b⟩ := wait e n
  have r := pushThrough a m.toNat lastCommands
  rw [show 4*(2*n)=8*n by omega] at r
  cases q
  · obtain ⟨u,v⟩ := forwarded b (train [.clear] finalTest)
    have p := remaining [.clear] u
    exact mt (r.trans v).eventual.mp p
  exact r.completes (found b _)

private theorem combine (a b : Nat) (cs : List Nat) : hold (a+b) cs=hold a (hold b cs) := by
  induction a with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih => rw [Nat.succ_add,hold_succ,hold_succ,ih]

theorem reverse {x : Nat} {g h : Op} {a b : Bool} (p : present x g h a b)
    (e : result g a b=result h a b) (r n : Nat) :
    let u := result g a b
    let s := runProgram x (r+1+n) [.clear]
    let i := (1:Int)+↑(index (!u))
    let a := run s (122+8*r)
    a i=false ∧
    if u then First s (120+8*(r+1+n)+22) ∧ ¬alarm.eventually (flip a i)
    else ¬alarm.eventually s ∧ First (flip a i) (6+(8*n+45)) := by
  let cs := hold (2*n) lastCommands
  obtain ⟨v,w⟩ := later p r (3::3::cs)
  rw [←e] at v
  have z := schedule p (r+1+n) [.clear]
  rw [←e] at z
  have t : start x r (3::3::cs)=runProgram x (r+1+n) [.clear] := by
    rw [runProgram,circuit,start,start,show 2*(r+1+n)=2*r+(2*n+1+1) by omega,
      combine (2*r),hold_succ (2*n+1),hold_succ (2*n)]
    rfl
  rw [t] at w
  dsimp only
  rw [show 122+8*r=120+8*r+2 by omega,run_add _ _ 2,w.eq]
  have k := perturb (m:=!(result g a b)) (x:=go (2*r) (go 30 (begin x (result g a b))))
    (by simpa using v) cs
  obtain ⟨a0,y,l,d⟩ := k
  have c := ending l n
  refine ⟨a0,?_⟩
  cases f : result g a b <;> rw [f] at z c d
  · exact ⟨z,d.completes c⟩
  exact ⟨z,mt d.eventual.mp c⟩

end Rule30.Watched.Control.Edge.Policy
