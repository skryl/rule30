import Rule30.BobbinLogicTailBoundaryClock

/-! The first failed division has a single command-local witness. The
test reads the current FIFO head, cursor, nine-position control, and
saturating zero count. There is no generation clock in this test. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary
open HiddenTile.Ivy.Fifo (Word)
open Action (rep)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def alarm (x : Machine) : Bool :=
  decide (x.1.pc=2 ∧ x.1.age=10 ∧ x.1.pos≠1 ∧ x.2.head?=some true)
def Silent (x : Machine) (n : Nat) := ∀t,t<n → alarm (run x t)=false

theorem Silent.add {x : Machine} {m n : Nat} (a : Silent x m) (b : Silent (run x m) n) :
    Silent x (m+n) := by
  intro t l
  by_cases e : t<m
  · exact a t e
  rw [show t=m+(t-m) by omega,run.add]
  exact b _ (by omega)

theorem Silent.succ {x : Machine} {n : Nat} (a : alarm x=false) (b : Silent (tick x) n) :
    Silent x (n+1) := by
  intro t l
  cases t with
  | zero => exact a
  | succ j => exact b j (by omega)

theorem low (c : Control) (w : Word) (n : Nat) :
    Silent (c,List.replicate n false++w) n := by
  induction n generalizing c w with
  | zero => intro t h;omega
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    apply Silent.succ (by simp [alarm])
    rw [tick,List.append_assoc]
    exact ih _ _

private theorem clear {z t : Nat} {w : Word} (h : test z w=(t,true)) (p : Digit) (i : PC)
    (a : z<10 ∨ i≠2 ∨ (scan p w).ones.head?=some 1) (v : Word) :
    Silent (⟨p,z,i⟩,w++v) w.length := by
  induction w generalizing z p v with
  | nil => intro j hj;cases hj
  | cons b w ih =>
    simp only [test,Prod.mk.injEq,Bool.and_eq_true] at h
    have no : edge z b=false := by simpa using h.2.1
    rw [List.length_cons,List.cons_append]
    apply Silent.succ
    · cases b with
      | false => simp [alarm]
      | true =>
        change z<10 ∨ i≠2 ∨ some p=some (1 : Digit) at a
        rcases a with l|r|e
        · simp [alarm,show z≠10 by omega]
        · simp [alarm,r]
        · simp [alarm,Option.some.inj e]
    · rw [tick,List.append_assoc,
        show advance ⟨p,z,i⟩ b=⟨p+1,rise z b,i⟩ by simp [advance,no]]
      refine ih (Prod.ext h.1 h.2.2) _ ?_ _
      cases b with
      | true => left;simp [rise]
      | false =>
        have u : z≠9 := by simpa [edge] using no
        rcases a with l|r|e
        · left;simp [rise];omega
        · exact Or.inr (Or.inl r)
        · exact Or.inr (Or.inr e)

theorem At.silent {x : Machine} {i : PC} {s : State} (h : At x i s)
    (a : i≠2 ∨ s.ones.head?=some 1) : Silent x x.2.length := by
  obtain ⟨⟨p,z,j⟩,w⟩ := x
  obtain ⟨b,c,e,⟨u,d,⟨t,_,f,_⟩,g⟩⟩ := h
  change z=10 at b
  change j=i at c
  change w=_ at g
  subst z j w
  change scan p (u++lows d)=s at e
  rw [←e,scan.append,close] at a
  simp only [pre,List.append_nil] at a
  change Silent (⟨p,10,i⟩,u++lows d) (u++lows d).length
  rw [List.length_append]
  apply Silent.add (clear f p i (Or.inr a) _)
  rw [process,lows,List.length_replicate]
  apply low

theorem time.add (x : Machine) (m n : Nat) :
    time x (m+n)=time x m+time (after x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ,time,after.add,ih,time,Nat.add_assoc]

theorem safeBlock {x : Machine} {n : Nat} (hn : 0<n) (h : Ready x (5*n)) :
    Silent x (time x 9) := by
  have q (i : PC) : i≠2 ∨ (row i.val).head?=some 1 := by decide +revert +kernel
  have s (j : Nat) (hj : j≤9) :
      Silent x (time x j) ∧ At (after x j) (index j) ⟨port j,rep (row j) n⟩ := by
    induction j with
    | zero =>
      unfold Ready at h
      rw [rep.mul] at h
      exact ⟨(by intro t l;cases l),h⟩
    | succ j ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      refine ⟨?_,progress hn (by omega) b⟩
      rw [time]
      apply a.add
      rw [date]
      apply b.silent
      have r := q ⟨j,by omega⟩
      change (⟨j,_⟩ : PC)≠2 ∨ (row j).head?=some 1 at r
      rw [show index j=⟨j,by omega⟩ by exact Fin.ext (Nat.mod_eq_of_lt (by omega))]
      rcases r with k|k
      · exact Or.inl k
      right
      cases n with
      | zero => contradiction
      | succ n =>
        rw [rep]
        cases f : row j <;> simp [f] at k ⊢
        exact k
  exact (s 9 (by decide)).1

theorem safeRounds {x : Machine} {n : Nat} (hn : 0<n) (k : Nat)
    (h : Ready x (5^k*n)) : Silent x (time x (9*k)) := by
  induction k generalizing n with
  | zero => intro t l;cases l
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at h
    rw [Nat.mul_succ,time.add]
    apply Silent.add (ih (by omega) h)
    rw [date]
    exact safeBlock hn (rounds (by omega) k h)

theorem pressure (p : Digit) (n : Nat) : (send p (rep unit n)).write=p+phase n := by
  have v : ∀q : Digit,(send q unit).write=q+1 := by decide +kernel
  induction n generalizing p with
  | zero => simp [rep,send.nil,phase]
  | succ n ih =>
    rw [rep,send.append,pre,v,ih,phase.add]
    exact (show ∀p q : Digit,p+1+q=p+(q+1) by decide) _ _

private theorem probe (q : Digit) (w : Word) :
    let x : Machine := (⟨4+q,10,2⟩,Y++w)
    Silent x 2 ∧ (run x 2).1.pos=1+q ∧ alarm (run x 2)=decide (q≠0) := by
  dsimp only
  refine ⟨Silent.succ (by simp [alarm,Y]) (Silent.succ (by simp [alarm,Y,tick])
    (by intro t l;omega)),?_,?_⟩
  · exact (show ∀q : Digit,4+q+1+1=1+q by decide) q
  · change decide ((2 : PC)=2 ∧ (10 : Nat)=10 ∧ (4+q+1+1 : Digit)≠1 ∧
      some true=some true)=_
    decide +revert

theorem sample {x : Machine} {n : Nat} (hn : 0<n) (h : Ready x n) :
    let t := time x 2+2
    Silent x t ∧ (run x t).1.pos=1+phase n ∧ alarm (run x t)=decide (phase n≠0) := by
  let s : State := ⟨4,rep unit n⟩
  have a : At x 0 s := h
  have f : after x 1=answer 0 s := a.fires
  have b : At (after x 1) 1 (turn s) := by
    rw [f]
    refine ⟨rfl,rfl,?_,⟨copies (children unit) n,0,?_,?_⟩⟩
    · rw [view,show delta 0=0 by rfl,Fin.add_zero]
    · exact (checked (w:=children unit) (by decide +kernel)).repeat hn
    · exact congrArg (· ++ lows 0) (batches unit n)
  have y : Silent x (time x 2) := by
    rw [time]
    apply Silent.add
    · rw [time,time,Nat.zero_add]
      exact a.silent (Or.inl (by decide))
    rw [date]
    exact b.silent (Or.inl (by decide))
  have h1 : ∃u,(turn s).ones=1::u := by
    cases n with
    | zero => contradiction
    | succ n =>
      dsimp only [s,turn]
      rw [rep,send.append]
      exact ⟨_,rfl⟩
  obtain ⟨u,o⟩ := h1
  have g : after x 2=(⟨4+phase n,10,2⟩,Y++(children u++lows (delta 1))) := by
    rw [after,b.fires,answer,o,show (turn s).write=4+phase n from pressure 4 n]
    simp only [children,List.flatMap_cons,List.append_assoc]
    rfl
  have p := probe (phase n) (children u++lows (delta 1))
  rw [←g,←date] at p
  dsimp only
  rw [run.add]
  exact ⟨y.add p.1,p.2⟩

def instant (x : Machine) (k : Nat) := time x (9*k+2)+2

theorem valuation (k m : Nat) (r : m%5≠0) :
    let x := seed (5^k*m)
    let t := instant x k
    Silent x t ∧ alarm (run x t)=true ∧ (run x t).1.pos=1+phase m := by
  let x := seed (5^k*m)
  have pos : 0<m := by omega
  have h : Ready x (5^k*m) := loaded _ (Nat.mul_pos (Nat.pow_pos (by decide)) pos)
  have s := safeRounds pos k h
  have u := sample pos (rounds pos k h)
  have e : phase m≠0 := fun a => r (congrArg Fin.val a)
  dsimp only [instant]
  rw [time.add,Nat.add_assoc,run.add,date]
  rw [decide_eq_true e] at u
  refine ⟨s.add ?_,u.2.2,u.2.1⟩
  rw [date]
  exact u.1

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary
