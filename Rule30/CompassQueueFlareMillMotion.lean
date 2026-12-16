import Rule30.CompassQueueFlareMillCode

/-!
One moving bit, sampled by an array of stationary receivers.
An ordinary 572-tick interval carries the high exactly one slot
west. All slots ahead of it stay low at those instants. Every
argument below allows arbitrary waiting before the first change.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
open Center.Reverse (word)
set_option Elab.async false

def slide (x : Row) (d : Int) : Row := fun j => x (j+d)
def delta (p : Nat) : Int := 13+286*↑p
def incoming (x : Row) (k j : Nat) := slide (run x (572*j-4)) (delta (k-j))
def Arrival (x : Row) (k : Nat) := Base x (point k) 59 ∧ x (point k)=true

variable {n i j r k p : Nat} {x : Row} {a d : Int}

theorem slideRun (x : Row) (d : Int) (t : Nat) :
    run (slide x d) t=slide (run x t) d := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,ih]
    funext u
    rw [Rule30.step,slide,slide,slide,slide,Rule30.step,
      show u-1+d=u+d-1 by omega,show u+1+d=u+d+1 by omega]

theorem slideWord (x : Row) (a d : Int) (t : Nat) :
    word (slide x d) a t=word x (a+d) t := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => rw [word,word,slide,ih,show a+1+d=a+d+1 by omega]

theorem marked (r : Nat) (h : i≤n) : Arrival (trigger n i r) (last n i) := by
  refine ⟨?_,high r h⟩
  intro u l
  rw [trigger,Copy.flip,if_neg (by unfold slot;omega),stable _ _ (by
    have a := (covered h).2;unfold point at l;omega)]
  exact same (by unfold point base;omega)

theorem pulse (r : Nat) (h : i≤n) (u : 0<j) (l : j≤last n i) :
    Cut.PulseAt (incoming (trigger n i r) (last n i) j) 9 true := by
  have f := (ready r h).signal (by decide)
  have a : Cut.PulseAt (run (trigger n i r) 22) (base (last n i)) false := f
  have b := a.flight (22*j-1)
  rw [←run_add,show 22+26*(22*j-1)=572*j-4 by omega,
    show base (last n i)-13*↑(22*j-1:Nat)=9+delta (last n i-j) by unfold delta base;omega,
    decide_eq_true (by omega : (22*j-1)%2=1),Bool.false_xor] at b
  rw [incoming,Cut.PulseAt,slideWord]
  refine ⟨?_,b.2⟩
  intro q e
  rw [slide,b.1 _ (by omega)]
  congr 1;omega

theorem shifted (x : Row) (k : Nat) (u : 0<j) :
    run (incoming x k j) 4=slide (run x (572*j)) (delta (k-j)) := by
  rw [incoming,slideRun,←run_add,Nat.sub_add_cancel (by omega)]

theorem movingBit (r : Nat) (h : i≤n) (l : j≤last n i) :
    Arrival (run (trigger n i r) (572*j)) (last n i-j) := by
  by_cases z : j=0
  · subst j;exact marked r h
  have u : 0<j := by omega
  have p := Cut.contact (pulse r h u l)
  have e := Cut.read p true
  have a := Cut.baseRun (Cut.openWest p) 4
  rw [show Cut.lag true=4 by decide,show Cut.pin true=8 by decide,shifted _ _ u,slide,
    show 8+delta (last n i-j)=point (last n i-j) by unfold delta point base;omega] at e
  rw [shifted _ _ u] at a
  refine ⟨?_,e⟩
  intro q b
  let d := delta (last n i-j)
  have v := a (q-d) (by unfold d delta;unfold point base at b;omega)
  rw [slide,show q-d+delta (last n i-j)=q by unfold d;omega] at v
  rw [v]
  exact same (by unfold d delta point base;omega)

theorem Arrival.visible (h : Arrival x k) (l : p≤k) :
    x (point p)=decide (k=p) := by
  rcases Nat.eq_or_lt_of_le l with rfl|v
  · exact h.2.trans (decide_eq_true rfl).symm
  rw [decide_eq_false (by omega : k≠p),h.1 _ (by unfold point base;omega),
    same (j:=59) (by unfold point base;omega)]
  decide

def read (x : Row) (p : Nat) : Word :=
  let a := point p
  [x (a-10),x (a-9),x (a-8),x (a-7),x a]

theorem Arrival.block (h : Arrival x k) (l : p≤k) :
    read x p=suffix++[decide (k=p)] := by
  rw [read,h.visible l,h.1 _ (by unfold point base;omega),h.1 _ (by unfold point base;omega),
    h.1 _ (by unfold point base;omega),h.1 _ (by unfold point base;omega)]
  have f : 59+(point p-10-point k)=49+286*((p:Int)-↑k) := by unfold point base;omega
  rw [same (i:=59+(point p-10-point k)) (j:=49) (by omega),
      same (i:=59+(point p-9-point k)) (j:=50) (by omega),
      same (i:=59+(point p-8-point k)) (j:=51) (by omega),
      same (i:=59+(point p-7-point k)) (j:=52) (by omega)]
  rfl

theorem readAt (r : Nat) (h : i≤n) (l : j≤last n i) (q : p≤last n i-j) :
    read (run (trigger n i r) (572*j)) p=suffix++[decide (j+p=last n i)] := by
  simp only [(movingBit r h l).block q,show last n i-j=p ↔ j+p=last n i by omega]

theorem heldLow (r : Nat) (h : p≤last n n) : wait n r (point p)=false := by
  rw [stable _ _ (by unfold point base bound gate;omega)]
  rw [same (j:=59) (by unfold point base;omega)]
  decide

theorem passInput (r : Nat) (h : i≤n) (l : j≤i) :
    let y := run (trigger n i r) (572*j)
    read y (last n 0)=((state (input n i) (5*j)).tape.take 5) ∧
    y (slot n 0)=decide (i=j) := by
  dsimp only
  rw [readAt r h (by unfold last;omega) (by unfold last;omega),slot,
    (movingBit r h (j:=j) (by unfold last;omega)).visible (by unfold last;omega),
    leading h l,input,queue,if_pos (by omega),start,CTS.initial]
  have e : i=j ↔ j+last n 0=last n i := by unfold last;omega
  have f : last n i-j=last n 0 ↔ i=j := by unfold last;omega
  simp only [←e,f]
  by_cases b : i=j
  · rw [b,Nat.sub_self,decide_eq_true rfl]
    exact ⟨rfl,trivial⟩
  rw [decide_eq_false b,show i-j=i-j-1+1 by omega]
  exact ⟨rfl,trivial⟩

theorem passOutput (r : Nat) (h : i≤n) (l : j≤n+1) :
    let y := run (trigger n i r) (572*(i+1+j))
    y (port n j)=true ∧ (∀ p,j<p → p≤n+1 → y (port n p)=false) ∧
    (∀ u<i+1+j,run (trigger n i r) (572*u) (port n j)=false) := by
  have a : i+1+j≤last n i := by unfold last;omega
  have z := movingBit r h a
  refine ⟨?_,?_,?_⟩
  · rw [port,show last n 0-(j+1)=last n i-(i+1+j) by unfold last;omega]
    exact z.2
  · intro p u v
    rw [port,z.visible (by unfold last;omega),decide_eq_false (by unfold last;omega)]
  intro u v
  rw [port,(movingBit r h (j:=u) (by omega)).visible (by unfold last;omega),
    decide_eq_false (by unfold last;omega)]

/-- The second stationary receiver. It reads the whole five-command
    input block, including the generated 1 at the last rotation. -/
theorem supply (r : Nat) (h : i≤n) (l : j≤n+1) :
    let k := i+1+j
    let t := 5*k
    let y := run (trigger n i r) (572*k)
    read y (last n 0-(n+2))=(state (input n i) t).tape.take 5 ∧
    y (port n (n+1))=decide (j=n+1) := by
  have a : i+1+j≤last n i := by unfold last;omega
  have p : last n 0-(n+2)≤last n i-(i+1+j) := by unfold last;omega
  have z := movingBit r h a
  dsimp only
  rw [z.block p,port,show n+1+1=n+2 by omega,z.visible p,moving h l,pending,packed,start,CTS.initial]
  have f : last n i-(i+1+j)=last n 0-(n+2) ↔ j=n+1 := by unfold last;omega
  simp only [f]
  by_cases b : j=n+1
  · rw [b,Nat.sub_self,decide_eq_true rfl]
    exact ⟨rfl,trivial⟩
  rw [decide_eq_false b,show n+1-j=n-j+1 by omega]
  exact ⟨rfl,trivial⟩

theorem reread (r : Nat) (h : i≤n) :
    let w := input n i
    let x := trigger n i r
    let k := i+1+(n+1)
    run x (572*i) (slot n 0)=true ∧ emitted w (head i)=pair ∧
    (writes w (5*k)).drop (5*(i+1))=pair++copies (n+1) ∧
    (∀ u<k, run x (572*u) (port n (n+1))=false) ∧
    run x (572*k) (port n (n+1))=true ∧
    (state w (head k)).tape.head?=some (run x (572*k) (port n (n+1))) ∧
    emitted w (head k)=pair := by
  have p := passOutput r h (Nat.le_refl (n+1))
  have q := (arrival h).2
  exact ⟨(passInput r h (Nat.le_refl _)).2.trans (decide_eq_true rfl),
    (departure h).2,(produced h (Nat.le_refl _)).2.2,p.2.2,p.1,
    q.1.trans (congrArg some p.1.symm),q.2⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
