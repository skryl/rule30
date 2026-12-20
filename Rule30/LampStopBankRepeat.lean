import Rule30.LampStopBankLoop

/-!
Unbounded feedback of a fixed broadcast response on a single
periodic installation. Changing only one generated request has
exactly the future produced by the other branch, however many
later requests are observed. The read sites travel west.
-/
namespace Rule30.LampStop.Bank.Loop
open TrackSpool.Quad (Q)
open TrackSpool.Duo (Action)
open Grid.Revisit.PhaseCounter
open Wheel (At Feed)
set_option Elab.async false
set_option maxHeartbeats 2500000

def state (v : List Action) (p : Bool) : Nat → Bool
  | 0 => p
  | n+1 => emit v (state v p n)
def tick (v : List Action) (n : Nat) := atTime v n+117
def site (v : List Action) (n : Nat) := location v n-3
def read (x : Row) (v : List Action) (n : Nat) := run x (tick v n) (site v n)
def answer (x : Row) (v : List Action) (n : Nat) : Q :=
  let i := atTime v n+(21176*v.length+35)
  let j := location v n-7480*↑v.length
  ⟨run x i (j+34),run x i (j+33)⟩
def changed (x : Row) (v : List Action) (n : Nat) :=
  Wheel.Edit.changed (run x (atTime v n)) (location v n)
def future (x : Row) (v : List Action) (n k : Nat) :=
  run (changed x v n) (atTime v (k+1)) (site v (n+(k+1)))

variable {x : Row} {v : List Action} {p : Bool} {n : Nat}
  {f : Feed} {s : Fin 4} {j : Int}

theorem switch (a : At x f n j s) :
    At (run (Wheel.Edit.changed x j) 2530) f (n+1) (j-935)
      ((f n).apply (Wheel.Edit.control s)) := by
  exact (Wheel.Edit.slot (op:=f n) (w:=Wheel.stock f (n+1) (j-935)) a.1
    (fun i l => (a.2 i l).trans (Wheel.arranged _ _ _ i l))).2.2

theorem alternate (h : Frame x v n p) :
    Frame (run (Wheel.Edit.changed x (location v n)) (2647*slots v-117))
      v (n+1) (emit v (!p)) := by
  obtain ⟨op,r,d⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos
    (by rw [←slots,size];omega : 0<(program v).length))
  have l : slots v=r.length+1 := by rw [slots,d,List.length_cons]
  have a := available v n
  rw [d] at a
  have z := switch h
  rw [a.first,swap,show swapped (seed p)=seed (!p) from rfl] at z
  have q := take a.rest z
  rw [←run_add,←Wheel.execute,←d,sends,
    show 2530+2647*r.length=2647*slots v-117 by omega,
    show index v n+1+r.length=index v (n+1) by unfold index;rw [Nat.mul_succ];omega,
    show location v n-935-935*↑r.length=location v (n+1) by
      unfold location index;rw [Nat.mul_succ];omega] at q
  exact q

theorem advance (h : Frame x v n p) (k : Nat) :
    Frame (run x (atTime v k)) v (n+k) (state v p k) := by
  induction k with
  | zero => simp [atTime,index,state,run,h]
  | succ k ih =>
    have a := next ih
    rw [←run_add,show atTime v k+2647*slots v=atTime v (k+1) by
      unfold atTime index;rw [Nat.mul_succ,Nat.mul_add]] at a
    exact a

theorem repeated (h : Frame x v 0 p) (n : Nat) :
    read x v n=state v p n ∧ answer x v n=scan (seed (state v p n)) v ∧
    (answer x v n).hi=read x v (n+1) := by
  have z := advance h n
  rw [Nat.zero_add] at z
  have q := advance h (n+1)
  rw [Nat.zero_add] at q
  obtain ⟨u,w⟩ := raw z
  simp only [←run_add] at u w
  have d := (here z).1
  have e := (here q).1
  rw [←run_add] at d e
  refine ⟨d,?_,?_⟩
  · rw [answer,u,w]
  rw [answer,read,tick,site,e,w];rfl

theorem only (x : Row) (v : List Action) (n : Nat) (i : Int) :
    changed x v n i≠run x (tick v n) i ↔ i=site v n := by
  rw [changed,Wheel.Edit.changed,←run_add,Wheel.Edit.flip,HiddenTile.Cascade.set,site,tick]
  by_cases d : i=location v n-3 <;> simp [d]

theorem consequence (h : Frame x v 0 p) (n k : Nat) :
    future x v n k=state v (!(read x v n)) (k+1) := by
  have a := advance h n
  rw [Nat.zero_add] at a
  have z := advance (alternate a) k
  have e := (here z).1
  have l : 8≤slots v := by rw [size];omega
  rw [←run_add,←run_add,show 2647*slots v-117+(atTime v k+117)=atTime v (k+1) by
      unfold atTime index;rw [Nat.mul_succ,Nat.mul_add];omega,
    show n+1+k=n+(k+1) by omega] at e
  have d (b : Bool) : state v (emit v b) k=state v b (k+1) := by
    clear e z
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (emit v) ih
  rw [future,changed,site,e,d,(repeated h n).1]

def input (p : Bool) := [true,!p]

theorem stock (v : List Action) :
    ∃c : Encoding,∀p,Frame (c.row (input p)) v 0 p := by
  obtain ⟨c,a⟩ := (periodic v).encoded
  refine ⟨c,?_⟩
  intro p
  have q := a (input p) 0
  rw [Nat.mul_zero,run,Wheel.state,show Wheel.input (input p)=pack (seed p) by cases p <;> rfl] at q
  rw [Frame,location,index,Nat.mul_zero]
  exact q

theorem result (v : List Action) :
    ∃c : Encoding,∀p n,
    let x := c.row (input p)
    read x v n=state v p n ∧
    answer x v n=scan (seed (read x v n)) v ∧
    (answer x v n).hi=read x v (n+1) ∧
    (∀i,changed x v n i≠run x (tick v n) i ↔ i=site v n) ∧
    ∀k,future x v n k=state v (!(read x v n)) (k+1) := by
  obtain ⟨c,a⟩ := stock v
  refine ⟨c,?_⟩
  intro p n
  obtain ⟨t,b,r⟩ := repeated (a p) n
  exact ⟨t,by rw [t];exact b,r,only _ _ _,consequence (a p) n⟩

end Rule30.LampStop.Bank.Loop
