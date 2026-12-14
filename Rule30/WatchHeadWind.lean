import Rule30.WatchHeadWheel

/-!
Prepare the common waiting controller from its desired state at arrival.
Its period-29 left tail is fixed as the delay varies. Inverting one
tick requires only 22 extra sites. During each pair of waiting ticks
the controller masks either value of the near datum.
-/
namespace Rule30.HeadDispatch
open Ruler (frame origin add)
open Watched.Control (Rail Pair pairs push)

def wind (p : Rail) : Rail := fun i => (pairs p (false,false) (i+1)).1

def arm : Nat → Rail
  | 0 => board
  | t+1 => wind (arm t)

def Tail (p : Rail) (a : Nat) := ∀ i, p (a+i)=bed i

variable {p q : Rail} {a : Nat} {x : Row} {j : Int}

private theorem onward (h : Tail p a) (d : Pair) (i : Nat) :
    pairs p d (a+i)=pairs bed (pairs p d a) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.add_succ,pairs,pairs,ih,h]

private theorem bed_sync (d : Pair) (i : Nat) :
    pairs bed d (22+i)=(bed (i+28),bed (i+27)) := by
  induction i with
  | zero =>
    obtain ⟨u,v⟩ := d
    cases u <;> cases v <;> decide +kernel
  | succ i ih =>
    rw [Nat.add_succ,pairs,ih]
    have tab : ∀ r : Fin 29, push (bed (22+r.val)) (bed (r.val+28),bed (r.val+27))=
        (bed (r.val+1+28),bed (r.val+1+27)) := by decide +kernel
    have f := tab ⟨i%29,by omega⟩
    simpa [bed,show (22+i%29)%29=(22+i)%29 by omega,
      show (i%29+28)%29=(i+28)%29 by omega,show (i%29+27)%29=(i+27)%29 by omega,
      show (i%29+1+28)%29=(i+1+28)%29 by omega,
      show (i%29+1+27)%29=(i+1+27)%29 by omega] using f

theorem Tail.wind (h : Tail p a) : Tail (HeadDispatch.wind p) (a+22) := by
  intro i
  rw [HeadDispatch.wind,show a+22+i+1=a+(22+(i+1)) by omega,
    onward h,bed_sync,bed,bed,show (i+1+28)%29=i%29 by omega]
  rfl

theorem arm.tail (t : Nat) : Tail (arm t) (1+22*t) := by
  induction t with
  | zero =>
    intro i
    rw [show 1+22*0+i=i+1 by omega];rfl
  | succ t ih =>
    rw [arm,show 1+22*(t+1)=1+22*t+22 by omega]
    exact ih.wind

private theorem wind_eq {n : Nat} (h : ∀ i<n, p i=q i) :
    ∀ i<n, wind p i=wind q i := by
  have a (k : Nat) (hk : k≤n) :
      pairs p (false,false) k=pairs q (false,false) k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pairs,pairs,h _ hk,ih (by omega)]
  exact fun i hi => congrArg Prod.fst (a (i+1) hi)

theorem arm.header (m : Nat) : ∀ i<6, arm (8*m) i=board i := by
  have e : ∀ i : Fin 6, arm 8 i.val=board i.val := by decide +kernel
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m ih =>
    have f (k : Nat) : ∀ i<6, arm (8*m+k) i=arm k i := by
      induction k with
      | zero => exact ih
      | succ k a =>
        rw [Nat.add_succ,arm,arm]
        exact wind_eq a
    intro i hi
    rw [Nat.mul_succ,f _ _ hi]
    exact e ⟨i,hi⟩

private theorem base (p : Rail) : wind p 0=p 0 ∧ wind p 1=(p 1 ^^ p 0) := by
  simp [wind,pairs,push,localRule]

private theorem mask (n : Nat) : arm (2*n) 0=true ∧ arm (2*n) 1=false := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.mul_succ,arm,arm,(base _).1,(base _).1,(base _).2,(base _).2,
      (base _).1,ih.1,ih.2]
    decide

private theorem back (p : Rail) (i : Nat) :
    localRule (wind p (i+2)) (wind p (i+1)) (wind p i)=p (i+2) := by
  change localRule (localRule (p (i+2)) (wind p (i+1)) (wind p i))
    (wind p (i+1)) (wind p i)=_
  simp [localRule]

private theorem tick (x : Row) (j : Int) :
    frame x 1 j=localRule (x j) (x (j+1)) (x (j+2)) := by
  simp [frame,run,step,show j+1+1=j+2 by omega]

private theorem outer (h : Left x j (wind p)) (i : Nat) :
    frame x 1 (j-1-↑(i+2:Nat))=p (i+2) := by
  rw [tick,show j-1-↑(i+2:Nat)+1=j-1-↑(i+1:Nat) by omega,
    show j-1-↑(i+2:Nat)+2=j-1-↑i by omega,h,h,h,back]

/-- The near datum may change the innermost controller cell at the
odd tick. A guaranteed 1 beside it prevents it leaking farther. -/
theorem paired (h : Left x j (wind (wind p))) (u : p 0=true) (v : p 1=false)
    (g : Gap x j 2) : Left (frame x 2) j p := by
  have a : x (j-1)=true := by simpa [(base _).1,u] using h 0
  have b : x (j-2)=false := by
    have z := h 1
    rw [show j-1-↑(1:Nat)=j-2 by omega,(base _).2,(base _).2,(base _).1,u,v] at z
    exact z
  have c : frame x 1 (j-1)=(!x j) := by
    rw [tick,a,Int.sub_add_cancel,show j-1+2=j+1 by omega,g (j+1) (by omega) (by omega)]
    simp [localRule]
  have d : frame x 1 (j-2)=true := by
    rw [tick,b,show j-2+1=j-1 by omega,a];rfl
  have l : frame x 1 j=x j := by
    rw [tick,g (j+1) (by omega) (by omega),g (j+2) (by omega) (by omega)]
    simp [localRule]
  have r : frame x 1 (j+1)=false := by
    rw [tick,g _ (by omega) (by omega),g _ (by omega) (by omega),g _ (by omega) (by omega)]
    rfl
  intro i
  rw [show (2:Nat)=1+1 by decide,add,tick]
  match i with
  | 0 =>
    rw [Int.natCast_zero,Int.sub_zero,Int.sub_add_cancel,show j-1+2=j+1 by omega,c,l,r,u]
    cases x j <;> rfl
  | 1 =>
    rw [show j-1-↑(1:Nat)=j-2 by omega,show j-2+1=j-1 by omega,
      show j-2+2=j by omega,d,c,l,v]
    cases x j <;> rfl
  | 2 =>
    rw [outer h 0,show j-1-↑(2:Nat)+1=j-2 by omega,d]
    have z := back p 0
    rw [(base _).2,u,v] at z
    exact z
  | i+3 =>
    rw [show j-1-↑(i+3:Nat)+1=j-1-↑(i+2:Nat) by omega,
      show j-1-↑(i+3:Nat)+2=j-1-↑(i+1:Nat) by omega,outer h (i+1),outer h i]
    have w : frame x 1 (j-1-↑(i+1:Nat))=wind p (i+1) := by
      cases i with
      | zero =>
        rw [show j-1-↑(0+1:Nat)=j-2 by omega,d,(base _).2,u,v];rfl
      | succ k => exact outer h k
    rw [w]
    exact back p (i+1)

theorem armed (n : Nat) (h : Left x j (arm (2*n))) (g : Gap x j (2*n)) :
    Ready (frame x (2*n)) j := by
  induction n generalizing x with
  | zero => rw [Nat.mul_zero,origin];exact h
  | succ n ih =>
    rw [Nat.mul_succ,arm,arm] at h
    have a := paired h (mask n).1 (mask n).2 (fun i l r => g i l (by omega))
    rw [show 2*(n+1)=2+2*n by omega,add]
    have k := shrink g (show 2≤2*(n+1) by omega)
    rw [show 2*(n+1)-2=2*n by omega] at k
    exact ih a k

end Rule30.HeadDispatch
