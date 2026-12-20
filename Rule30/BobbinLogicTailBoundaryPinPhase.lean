import Rule30.BobbinLogicTailBoundaryPinWire

/-! Phase-only read for a promise on the first nonzero base-five digit.
Every earlier raw insertion request has command phase 1, 2, or 3. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four.Pin
open HiddenTile.Ivy.Fifo (Word)
open Action (rep)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

def ordinary (p : Digit) := p≠0 ∧ p≠4

private theorem start {w : Word} {z t : Nat} (h : test z w=(t,true)) (u : Word)
    (p : Digit) (s : Mode) (i : PC) (k : z≤10) (e : agrees p s z=true)
    (j : Nat) (l : j<w.length)
    (a : armed (run (⟨p,s,i⟩,w++u) j)=true) :
    s=0 ∧ (scan p w).ones.head?=some (run (⟨p,s,i⟩,w++u) j).1.pos := by
  induction w generalizing p s z i u j with
  | nil => cases l
  | cons b w ih =>
    cases j with
    | zero =>
      cases b with
      | false => simp [armed,run] at a
      | true => exact ⟨by simpa [armed,run] using a,rfl⟩
    | succ j =>
      simp only [test,Prod.mk.injEq,Bool.and_eq_true] at h
      have no : edge z b=false := by simpa using h.2.1
      have v := compatible _ _ _ _ k e no
      rw [run,List.cons_append,next,List.append_assoc] at a ⊢
      obtain ⟨g,q⟩ := ih (Prod.ext h.1 h.2.2) _ _ _ _ (by cases b <;> simp [rise] <;> omega)
        v j (by simpa using l) a
      simp only [agrees,decide_eq_true_eq] at e v
      have r := v.1.mpr g
      cases b with
      | true => contradiction
      | false =>
        have : z≠9 := by simpa [edge] using no
        simp [rise] at r
        exact ⟨e.1.mp (by omega),q⟩

private theorem none (c : Control) (w : Word) (n j : Nat) (l : j<n) :
    armed (run (c,List.replicate n false++w) j)=false := by
  induction n generalizing c w j with
  | zero => cases l
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    cases j with
    | zero => rfl
    | succ j =>
      rw [run,next,List.append_assoc]
      exact ih _ _ _ (by omega)

def Normal (x : Cut) := Good x ∧ ∃p,(view x).ones.head?=some p ∧ ordinary p

theorem origin {x : Cut} (h : Normal x) {j : Nat} (l : j<width x)
    (a : armed (run (enter x) j)=true) : ordinary (run (enter x) j).1.pos := by
  obtain ⟨g,p,b,e⟩ := h
  by_cases r : j<x.data.length
  · obtain ⟨t,_,f⟩ := g
    have u := start f [] x.pos 0 x.pc (by decide)
      ((show ∀p : Digit,agrees p 0 10=true by decide) x.pos) j r
    rw [List.append_nil] at u
    have y : (view x).ones.head?=some (run (enter x) j).1.pos := (u a).2
    rw [b] at y
    exact (Option.some.inj y) ▸ e
  · obtain ⟨s,d⟩ := Four.first g
    rw [show j=x.data.length+(j-x.data.length) by omega,run.add,d] at a
    rw [width,pad,List.length_replicate] at l
    rw [pad,none _ _ _ _ (by omega)] at a
    contradiction

theorem before {x : Cut} {n : Nat} (h : ∀i,i<n → Clear (after x i))
    (g : ∀i,i<n → Normal (after x i)) {j : Nat} (l : j<time x n)
    (a : armed (run (enter x) j)=true) : ordinary (run (enter x) j).1.pos := by
  induction n with
  | zero => cases l
  | succ n ih =>
    by_cases c : j<time x n
    · exact ih (fun i k => h i (by omega)) (fun i k => g i (by omega)) c
    have u := (prepare (n:=n) (x:=x) (fun i k => h i (by omega))).1
    rw [time] at l
    rw [show j=time x n+(j-time x n) by omega,run.add,u] at a ⊢
    exact origin (g n (by omega)) (by omega) a

theorem atGroup {x : Cut} {j n : Nat} (p : 0<n) (l : j≤9) (h : At x j n) : Normal x := by
  have d : ∀i : Fin 10,(row i.val).head?=some 1 ∨ (row i.val).head?=some 2 ∨
      (row i.val).head?=some 3 := by decide +kernel
  have v := d ⟨j,by omega⟩
  change (row j).head?=some 1 ∨ (row j).head?=some 2 ∨ (row j).head?=some 3 at v
  refine ⟨h.1,?_⟩
  rw [h.2.2]
  cases n with
  | zero => contradiction
  | succ n =>
    rw [rep]
    cases e : row j with
    | nil => simp [e] at v
    | cons a w =>
      simp [e] at v
      exact ⟨a,rfl,by rcases v with rfl|rfl|rfl <;> exact ⟨by decide,by decide⟩⟩

theorem nominal {x : Cut} {n : Nat} (p : 0<n) (k : Nat)
    (h : Ready x (5^k*n)) (j : Nat) (l : j≤9*k) : Normal (after x j) := by
  induction k generalizing n j with
  | zero =>
    rw [show j=0 by omega,after]
    rw [Nat.pow_zero,Nat.one_mul] at h
    refine ⟨h.1,?_⟩
    rw [h.2.2]
    cases n with
    | zero => contradiction
    | succ n => exact ⟨1,rfl,by decide,by decide⟩
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at h
    by_cases e : j≤9*k
    · exact ih (by omega) h _ e
    rw [show j=9*k+(j-9*k) by omega,after.add]
    exact atGroup p (by omega) (block p (rounds (by omega) k h) _ (by omega))

private theorem endpoints {x : Cut} {n : Nat} (p : 0<n) (h : Ready x n) :
    Normal (after x 1) ∧ ∃u,(after x 2).data=Y++u := by
  have k : ∃u,(send 4 (rep unit n)).ones=1::u := by
    cases n with
    | zero => contradiction
    | succ n => rw [rep,send.append];exact ⟨_,rfl⟩
  obtain ⟨u,b⟩ := k
  have g : (view (after x 1)).ones=1::u := by
    rw [after,after,rotate.view,h.2.2];exact b
  refine ⟨⟨(last p h).1,1,by rw [g];rfl,by decide,by decide⟩,children u,?_⟩
  rw [after,rotate,g];rfl

theorem position {a : Cell} {t : Nat} (z : a.1.pos=0) (h : read (run a t)=true)
    (j : Nat) (l : j≤t) : (run a j).1.pos=phase j := by
  induction j with
  | zero => exact z
  | succ j ih =>
    have s := ih (by omega)
    have u := live h j (by omega)
    rw [run.add,phase.add,←s]
    generalize run a j=y at *
    obtain ⟨p,w⟩ := y
    cases w with
    | nil => contradiction
    | cons b w => rfl

theorem ordinaryBefore (k m : Nat) (r : m%5≠0) :
    let x := init (5^k*m)
    ∀j,j<instant x k → armed (run (enter x) j)=true → ordinary (phase j) := by
  let x := init (5^k*m)
  have p : 0<m := by omega
  have h : Ready x (5^k*m) := ⟨init.good _ (Nat.mul_pos (Nat.pow_pos (by decide)) p),rfl,initial _⟩
  have v := rounds p k h
  obtain ⟨e,u,b⟩ := endpoints p v
  rw [←after.add] at e b
  have z (j : Nat) (l : j<9*k+2) : Clear (after x j) ∧ Normal (after x j) := by
    by_cases a : j≤9*k
    · exact ⟨cycles p k h j a,nominal p k h j a⟩
    rw [show j=9*k+1 by omega]
    exact ⟨by rw [after.add];exact last p v,e⟩
  have g (j : Nat) (l : j<9*k+2) := (z j l).1
  dsimp only
  intro j l a
  rw [←position rfl (firstHit k m r).2.1 j (Nat.le_of_lt l)]
  by_cases q : j<time x (9*k+2)
  · exact before g (fun i f => (z i f).2) q a
  change j<time x (9*k+2)+2 at l
  change armed (run (enter x) j)=true at a
  rw [show j=time x (9*k+2)+(j-time x (9*k+2)) by omega,run.add,(prepare g).1,enter,b] at a
  rcases show j-time x (9*k+2)=0 ∨ j-time x (9*k+2)=1 by omega with t|t <;>
    rw [t] at a <;> contradiction

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary.Four.Pin
