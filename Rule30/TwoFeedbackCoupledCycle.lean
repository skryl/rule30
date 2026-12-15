import Rule30.TwoFeedbackCoupledPhysical

/-!
After the first Y exhaustion, a complete four-pass cycle performs
eighteen ordinary instructions. Both increments occur on arbitrarily
many returns with arbitrarily large X.
-/
namespace Rule30.Two.Feedback.Coupled
open Quad Quad.Station Recurrent Wall

def orbit (x y : Nat) := Station.encoding.row (input x y false)

def execute (s : Config PC) (n : Nat) := iterateSource (Two.step program) s n

private theorem add (s : Config PC) (m n : Nat) : execute s (m+n)=execute (execute s m) n := by
  unfold execute
  induction m generalizing s with
  | zero => simp [iterateSource]
  | succ m ih => rw [Nat.succ_add,iterateSource,ih];rfl

private theorem initial (x y : Nat) (a : y≤x) : execute (source x y) (2*y)=source (x-y) 0 := by
  induction y generalizing x with
  | zero => rfl
  | succ y ih =>
    cases x with
    | zero => omega
    | succ x =>
      rw [show 2*(y+1)=2+2*y by omega,add,Nat.succ_sub_succ]
      exact ih x (by omega)

private theorem increment (n : Nat) :
    execute (source (n+4) 0) 5=⟨.charged,n+5,1⟩ := by
  unfold source execute
  repeat (rw [iterateSource]; simp [Two.step,program])
  rfl

private theorem charge (n : Nat) :
    execute (source (n+4) 0) 11=⟨.charged,n+4,0⟩ := by
  rw [show 11=5+6 by rfl,add,increment]
  unfold execute
  repeat (rw [iterateSource]; simp [Two.step,program])
  rfl

private theorem release (n : Nat) :
    execute (source (n+4) 0) 16=source (n+1) 1 := by
  rw [show 16=11+5 by rfl,add,charge]
  unfold source execute
  repeat (rw [iterateSource]; simp [Two.step,program])
  rfl

private theorem close (n : Nat) :
    execute (source (n+4) 0) 18=source n 0 := by
  rw [show 18=16+2 by rfl,add,release]
  unfold source execute
  repeat (rw [iterateSource]; simp [Two.step,program])
  rfl

private theorem recurrent (x y k : Nat) (p : y+4*k≤x) :
    execute (source x y) (2*y+18*k)=source (x-(y+4*k)) 0 := by
  induction k with
  | zero => exact initial x y (by omega)
  | succ k ih =>
    let n := x-(y+4*(k+1))
    rw [show 2*y+18*(k+1)=2*y+18*k+18 by omega,add,ih (by omega),
      show x-(y+4*k)=n+4 by unfold n;omega]
    change execute (source (n+4) 0) 18=source n 0
    exact close n

def Sync (x y i t : Nat) (c : Config PC) :=
  execute (source x y) i=c ∧ simulation.Rel c (run (orbit x y) t)

theorem cycle (x y k : Nat) (p : y+4*k+4≤x) :
    let n := x-(y+4*k)-4
    let t := 546*(y+4*k)
    let i := 2*y+18*k
    Sync x y i t (source (n+4) 0) ∧
    Sync x y (i+5) (t+546) ⟨.charged,n+5,1⟩ ∧
    Sync x y (i+11) (t+1092) ⟨.charged,n+4,0⟩ ∧
    Sync x y (i+16) (t+1638) (source (n+1) 1) ∧
    Sync x y (i+18) (t+2184) (source n 0) := by
  let n := x-(y+4*k)-4
  have e : x-(y+4*k)=n+4 := by unfold n;omega
  have a := Station.compiled x y false
  obtain ⟨r,l,q,f,g⟩ := a.visit (y+4*k) (by omega)
  rw [Station.count] at g
  change y-(y+4*k)+l.val=(if y+4*k≤y then y-(y+4*k) else (4-((y+4*k)-y)%4)%4) at g
  have z : l=0 := Fin.ext (by show l.val=0;split at g <;> omega)
  subst l
  have b : y-(y+4*k)=0 := by omega
  rw [e,b] at q f
  have o : run (orbit x y) (546*(y+4*k))=board r (n+4) 0 (padding x y) := by
    rw [orbit,Station.launch,f]
  have c := recurrent x y k (by omega)
  rw [e] at c
  dsimp only [Sync]
  rw [add _ _ 5,add _ _ 11,add _ _ 16,add _ _ 18,c,
    run_add _ _ 546,run_add _ _ 1092,run_add _ _ 1638,run_add _ _ 2184,o]
  refine ⟨⟨rfl,View.launch q⟩,⟨increment n,?_⟩,⟨charge n,?_⟩,⟨release n,?_⟩,close n,?_⟩
  · rw [lap]
    exact View.launch q.next
  · rw [show 1092=546+546 by decide,run_add,lap,lap]
    exact View.launch q.next.next
  · rw [show 1638=546+546+546 by decide,run_add,run_add,lap,lap,lap]
    exact View.launch q.next.next.next
  · rw [show 2184=546+546+546+546 by decide,run_add,run_add,run_add,lap,lap,lap,lap]
    exact View.launch q.next.next.next.next

end Rule30.Two.Feedback.Coupled
