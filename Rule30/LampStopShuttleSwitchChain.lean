import Rule30.LampStopShuttleSwitchTrain

/-!
An arbitrary prefix of the actual source has already been read.
At the next input letter, changing only one newly written bit
reverses every subsequent generated cursor before the remaining
letters and the stationary decision. All delays are determined by
positions and lengths alone.
-/
namespace Rule30.LampStop.Shuttle.Switch
open Packet TritLatch
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2400000

def initial := instruction true ++ instruction true
def base (k : Nat) := 3456*(k+1)
def tick (k : Nat) := base k+218
def observe (x : Row) (k l : Nat) (u : Commands) (t : Nat) : Row :=
  if t<base k then run x t else cut (run x (base k)) l u (t-base k)

def Installed (x : Row) (bs : Word) (u : Commands) :=
  Live x (stateBit true) (script (stream bs)++u) ∧ Inverts u

variable {x : Row} {u : Commands} {p b c : Bool} {a w z : Word}

theorem peel (bs : Word) :
    script (stream bs)=initial++bs.flatMap entry := by
  have h : script (bs.flatMap (fun b => [true,b]))=bs.flatMap entry := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons,script,List.flatMap_append,←script,←script,ih,List.flatMap_cons]
      rw [script,List.flatMap_cons,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rfl
  rw [stream,script,List.flatMap_cons,List.flatMap_cons,←script,h,initial,List.append_assoc]

theorem phase (bs : Word) : visit true bs=parity bs := by
  have h := Shuttle.cursor bs
  rw [peel,Machine.execute_append,show trit.execute (stateBit true) initial=stateBit true by
    decide +kernel,action] at h
  generalize visit true bs=q at *; generalize parity bs=r at *; cases q <;> cases r <;> first | rfl | simp_all [stateBit]

theorem join (p : Bool) (a w : Word) : visit p (a++w)=visit (visit p a) w := by
  induction a generalizing p with
  | nil => rfl
  | cons b a ih => rw [List.cons_append,visit,ih,visit]

theorem Installed.ready (h : Installed x (a++w) u) :
    Live (run x (base a.length)) (stateBit (parity a)) (queue w u) := by
  obtain ⟨d,_⟩ := h
  rw [peel,List.append_assoc,←queue] at d
  have q := d.skip
  rw [show initial.length=16 from rfl,
    show trit.execute (stateBit true) initial=stateBit true by decide +kernel] at q
  have g := q.drop
  rw [←run_add,phase,show 216*16+3456*a.length=base a.length by unfold base;omega] at g
  exact g

theorem Installed.train {bs : Word} (h : Installed x bs u) (t : Nat) :
    pulse.fires (run x t) ↔ due (bs.length+1) u≤t ∧
      (t-due (bs.length+1) u)%17=0 ∧ Halts CTS.next CTS.halted (source bs) := by
  have p : trit.execute (stateBit true) (script (stream bs)++u)=stateBit (!parity bs) := by
    rw [Machine.execute_append,Shuttle.cursor,h.2]
  rw [h.1.alarm p,List.length_append,extent,length,halts,Bool.not_eq_true',
    parity,decide_eq_false_iff_not,show bs.count false%2=1 ↔ ¬bs.count false%2=0 by omega,
    show 216*(8*(2*(bs.length+1))+u.length)+21=due (bs.length+1) u by unfold due;omega]

theorem Installed.fresh (h : Installed x (a++b::w) u) :
    let j := site w.length u
    run x (base a.length+216) j=false ∧ run x (base a.length+217) j=false ∧
    run x (tick a.length) j=parity a := by
  dsimp only
  rw [tick,run_add _ _ 216,run_add _ _ 217,run_add _ _ 218]
  exact h.ready.cursor

theorem only (x : Row) (k l : Nat) (u : Commands) (i : Int) :
    observe x k l u (tick k) i≠run x (tick k) i ↔ i=site l u := by
  rw [observe,tick,if_neg (by omega),show base k+218-base k=218 by omega,
    cut,if_neg (by decide),Nat.sub_self,run,flip,run_add]
  by_cases h : i=site l u <;> simp [h]

theorem before (x : Row) (k l : Nat) (u : Commands) (t : Nat) (h : t<tick k) :
    observe x k l u t=run x t := by
  rw [observe]
  split
  · rfl
  rw [cut,if_pos (by unfold tick at h;omega),←run_add,Nat.add_sub_of_le (by omega)]

theorem follow (x : Row) (k l : Nat) (u : Commands) (t : Nat) (h : tick k≤t) :
    observe x k l u t=run (flip (run x (tick k)) (site l u)) (t-tick k) := by
  unfold tick at *
  rw [observe,if_neg (by omega),cut,if_neg (by omega),Nat.sub_sub,run_add x _ 218]

theorem Installed.links (h : Installed x (a++b::(z++c::w)) u) :
    let t := tick (a.length+1+z.length)
    let j := site w.length u
    observe x a.length (z++c::w).length u t j=(!run x t j) := by
  have r := chain h.ready
  dsimp only at *
  rw [observe,if_neg (by unfold tick base;omega),
    show tick (a.length+1+z.length)=base a.length+(3456+(3456*z.length+218)) by
      unfold tick base;omega,Nat.add_sub_cancel_left,run_add x (base a.length)]
  exact r

theorem Installed.compared (h : Installed x (a++b::w) u) (t : Nat) :
    let l := (a++b::w).length
    pulse.fires (observe x a.length w.length u t) ↔ due (l+1) u≤t ∧
      (t-due (l+1) u)%17=0 ∧ ¬Halts CTS.next CTS.halted (source (a++b::w)) := by
  dsimp only
  have d : base a.length+due (w.length+1) u=due ((a++b::w).length+1) u := by
    rw [List.length_append,List.length_cons]
    unfold base due;omega
  rw [observe]
  split
  · rename_i g
    rw [h.train]
    simp only [show ¬due ((a++b::w).length+1) u≤t by omega,false_and]
  rw [changed h.ready h.2,Nat.sub_sub,d,←phase,←join,phase,parity,decide_eq_true_eq,
    halts,show (a++b::w).count false%2=0 ↔ ¬(a++b::w).count false%2=1 by omega,
    show due (w.length+1) u≤t-base a.length ↔ due ((a++b::w).length+1) u≤t by
      have : 0<due (w.length+1) u := by unfold due;omega
      omega]

end Rule30.LampStop.Shuttle.Switch
