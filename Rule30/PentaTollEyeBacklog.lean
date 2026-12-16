import Rule30.PentaTollEyePending

/-! Exact outstanding word at arbitrarily late physical
boundaries. This counts high events independently of the
amount of time the return needs. -/
namespace Rule30.Penta.Toll.Eye
set_option Elab.async false
variable {Q : Type} {u : Station.Driver Q} {x : Row}

def backlog (u : Station.Driver Q) (x : Row) (j : Nat) :=
  (Triad.beginAt u.s).length+(sentOut u x 0 (u.D*j)).length-(received u x 0 j).length

theorem Round.left {k j n : Nat} (a : Round u x k j n) :
    Triad.beginAt u.s ++ sentOut u x 0 (u.D*j)=
      received u x 0 j ++ received u x j n := by
  have b := a.total
  rw [Matched,received,merge,Nat.zero_add] at b
  exact b.symm

theorem Round.size {k j n : Nat} (a : Round u x k j n) :
    backlog u x j=(received u x j n).length := by
  rw [backlog,←List.length_append,a.left,List.length_append]
  omega

theorem follow {k j n m : Nat} (e : u.fits x)
    (a : Round u x k j n) (b : Round u x (k+1) (j+n) m) :
    received u x (j+n) m=(Triad.read u.p (phase u x j) (received u x j n)).out :=
  List.append_cancel_left (b.left.symm.trans (a.pending e))

theorem Ordered.history (o : Ordered u x) (e : u.fits x) (k : Nat) :
    ∃j n,Round u x k j n ∧ ∀t,
      generation u.p false (Triad.beginAt u.s) (k+t)=
        generation u.p (phase u x j) (received u x j n) t := by
  induction k with
  | zero =>
    obtain ⟨n,a⟩ := o.start
    have g := a.total
    rw [Matched,Nat.mul_zero,Nat.zero_add,show sentOut u x 0 0=[] from rfl,List.append_nil] at g
    exact ⟨0,n,a,fun t => by rw [g,Nat.zero_add];rfl⟩
  | succ k ih =>
    obtain ⟨j,n,a,p⟩ := ih
    obtain ⟨m,b⟩ := a.next e o
    refine ⟨j+n,m,b,fun t => ?_⟩
    rw [show k+1+t=k+(t+1) by omega,p,generation,(sweep u e j n).1,follow e a b]

theorem Ordered.backlog (o : Ordered u x) (e : u.fits x) (k : Nat) :
    ∃j n,k≤j ∧
      received u x j n=generation u.p false (Triad.beginAt u.s) k ∧
      Eye.backlog u x j=(generation u.p false (Triad.beginAt u.s) k).length := by
  obtain ⟨j,n,a,b⟩ := o.history e k
  have g := b 0
  rw [Nat.add_zero,generation] at g
  exact ⟨j,n,a.lower,g.symm,a.size.trans (congrArg List.length g.symm)⟩

end Rule30.Penta.Toll.Eye
