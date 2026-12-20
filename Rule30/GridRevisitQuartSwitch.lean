import Rule30.GridRevisitQuartAlarm

/-!
Any pair of four-state transformations controlled by one logical input.
Four equal-length physical jobs apply a transformation conditionally.
The immutable program contains up to three copies of the controlling
literal per transformation. No orbit state enters its installation.

The certificate packs 256 four-job programs in little-endian table
order. Rebuild with python -m research.general.grid_revisit.grid_revisit_switch.
-/
namespace Rule30.Grid.Revisit.Quart.Switch
open Finite

abbrev Op := State → State

def read (w i : Nat) : State := ⟨(w >>> (2*i))%4,by omega⟩
def index (f : Op) : Fin 256 :=
  ⟨(f 0).val+4*(f 1).val+16*(f 2).val+64*(f 3).val,by
    have a : (f 0).val<4 := (f 0).isLt
    have b : (f 1).val<4 := (f 1).isLt
    have c : (f 2).val<4 := (f 2).isLt
    have d : (f 3).val<4 := (f 3).isLt
    omega⟩

theorem indexed (f : Op) (s : State) : read (index f).val s.val=f s := by
  have a : (f 0).val<4 := (f 0).isLt
  have b : (f 1).val<4 := (f 1).isLt
  have c : (f 2).val<4 := (f 2).isLt
  have d : (f 3).val<4 := (f 3).isLt
  obtain (rfl|rfl|rfl|rfl) := (by decide : ∀i : State,i=0 ∨ i=1 ∨ i=2 ∨ i=3) s
  all_goals
    apply Fin.ext
    simp only [index,read,Nat.shiftRight_eq_div_pow]
    first
    | rw [show 2^(2*(0:State).val)=1 by decide]
    | rw [show 2^(2*(1:State).val)=4 by decide]
    | rw [show 2^(2*(2:State).val)=16 by decide]
    | rw [show 2^(2*(3:State).val)=64 by decide]
    omega

private def catalog : Nat := 0xfc9b92f20e41c9f93720e41c9f63720d81c9f87708e41c9ed2f20b41c9b935a0b41c8393f20e41c9ec6f08b41c9f636c0e41c9e726c0b41c95e2b60b41c9f1b630e41c9f4b648e41c8393f09e11c953a0f0b41c9387588b41c9ed2da0e41c9b93720e41c9db26c09c1c9ec6d88e41c9ad2da0e41c9b92da0b41c99b23c0d81c9ac6d88e41c9db2360e41c99b2360e41c95b2360e41c8390720e41c9cb7b18e41c9b27690e49b1362720e41c92c6d88e41c9de3ce0e41c8393ec0d81c95e2ce0e41c9c7ba58e41c9ed2720b41c9a723c0e41c95b23c0d89692d2720e41c97636c0e41c96723c0e41c95e3b60b41c971b630e41c8393e32c61c92723c0e41c95cac68e41c91cac68e41c9e36390e41c9ce7c98e41c8393e91c91c9387708e41c8393e4ad21c9ac6c68d81c91b23c0d81c9b86588b41c9cdbc38e49693925a0e41c971b690d81c931b630e41c9236390e41c9327690e41c953a8f0b41c9386588b41c9f933c09c1c9f92f20e41c8393da0b41c9f86f08e41c9ad2f20b41c9ad3ce0d81c8393720e41c9ac6f08b41c9f626c0e41c9a726c0b41c9762720d89391e2720e41c8393d89b11c8393709e11c9362720d81c9237270d81c9ed35a0e41c9b92f20e41c83935a0b41c9b86f08e41c9ad3da0e4d69ed2f20e41c99b3bc0d81c9ac7d88e41c9b626c0e41c99b3b60e41c95b2b60e41c986f8d8e41c8393589b11c9b26690e41c952e0f0e41c92c7588e41c8393b606c1c83936c0d81c8392da0b41c91e24e0e41c83933606c1c9a733c0e41c95b2bc0d81c9a1f1b0e41c8392b606c1c96733c0e41c9673ce09c1c961f1b0e41c83923606c1c83930db1b1c83928db1b1c83920db1b1c839396b631c839316b631c83925a0b41c839216b631c839364ad21c9a4f1c8e41c839325a1e1c9ac6708b41c93626c0e41c998e968e41c8392a5a1e1c918e968e41c8392589b11c9326690e41c839225a1e1c93269b09c1c9f633c0b41c8393bc09c1c9f62f20d81c9f1b1b0b41c8393ce0781c83933c09c1c8392f20e41c91b24e0b41c9f62ec0e41c8392bc09c1c9762f20d81c9f1a630e41c83938f34b1c83923c09c1c83928f34b1c83920f34b1c9ed25a0e41c9b92720e41c95b26c09c9b13926c0e41c83934e0781c99b3ce0b41c95b2ce0b41c986fa58b41c96d25a0e41c99b3360e41c95b3b60e41c946f8d8e41c92d25a0e41c839343a361c952f0f0e41c912f0f0e41c9de34e0e41c8392ec0d81c95e3ce0e41c947ba58e41c8392ce0781c9a72bc0e41c95b3ce0b41c9a1e1b0e41c9762ec0e41c9673bc0e4bb1762f20e41c971a630e41c8392e32c61c8392c3a361c95cbc68e41c91cb468e41c8393b918d1c9392720e41c8392e91c91c913b270e41c83924e0781c839313b271c839293b271c839213b271c8392b918d1c964e9c8e41c958f968e41c931a630e41c83923918d1c839243a361c958e468b41c931a9b0b41c9f4b1c8b41c8393c6a721c8393a724e1c9f86708e41c83939cb931c83931cb931c8392720e41c83921cb931c9dca968b41c92726c0b41c8392a724e1c9f1ae30e41c9f4a648e41c8392709e11c83922724e1c9237a70d81c9ec69689c1c839346a721c91b26c09c1c9b86708e41c98b7c98b41c9b26390b41c8393499391c9ac6588e48f1272720e41c989fc38b41c946fc389c1c906f8d8e41c90b7b18e41c9b26e90e41c952e8f0e41c92c6588e41c83939b3871c83926c0d81c83929b3871c83921b3871c92d2720b41c83933192d1c8392c99391c9a1e9b0e41c974a9c8b41c8392b192d1c95cb968b41c971ae30e41c8392632c61c83923192d1c95ca468e41c91cbc68e41c9e36b90e41c839246a721c8392691c91c9386708e41c839264ad21c9a4e1c8e41c8392499391c92c6708b41c90dbc38e41c964e1c8e41c958e168e41c931ae30e41c9237b90e41c9326e90e41c931ae90d899374af20e4

def instruction (b : Bool) (z : Nat) : Job :=
  ⟨[b && z.testBit 10],0,fun i => read z i.val⟩

def program (b : Bool) (u : Fin 256) : List Job :=
  let z := catalog >>> (44*u.val)
  [instruction b z,instruction b (z >>> 11),
   instruction b (z >>> 22),instruction b (z >>> 33)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem checked : ∀i : Fin 256, ∀b : Bool, ∀s : State,
    eval s (program b i)=(if b then read i.val s.val else s) := by
  decide +kernel

theorem correct (s : State) (b : Bool) (f : Op) :
    eval s (program b (index f))=(if b then f s else s) := by
  rw [checked,indexed]

open HiddenTile
open Restart (Bits)
open Register (detector)

structure Branch where
  pin : Nat
  onZero : Op
  onOne : Op

def Branch.bit (a : Branch) (w : Bits) := w[a.pin]?.getD false
def Branch.step (a : Branch) (w : Bits) (s : State) :=
  if a.bit w then a.onOne s else a.onZero s

def Branch.jobs (a : Branch) (w : Bits) :=
  program (!(a.bit w)) (index a.onZero) ++ program (a.bit w) (index a.onOne)

def execute (w : Bits) (s : State) : List Branch → State
  | [] => s
  | a::rs => execute w (a.step w s) rs

def compile (rs : List Branch) (w : Bits) := rs.flatMap (fun a => a.jobs w)

theorem passed (s : State) (qs rs : List Job) :
    eval s (qs++rs)=eval (eval s qs) rs := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih => exact ih (q.step s)

theorem selected (s : State) (a : Branch) (w : Bits) :
    eval s (a.jobs w)=a.step w s := by
  rw [Branch.jobs,passed,correct,correct,Branch.step]
  cases a.bit w <;> rfl

theorem computed (s : State) (rs : List Branch) (w : Bits) :
    eval s (compile rs w)=execute w s rs := by
  induction rs generalizing s with
  | nil => rfl
  | cons a rs ih =>
    change eval s (a.jobs w++compile rs w)=_
    rw [passed,selected,execute,ih]

theorem available (s : State) (b : Bool) (z : Fin 256) (rs : List Job) :
    (∀u,legal u rs) → legal s (program b z++rs) := by
  intro g
  simp only [program,List.cons_append,List.nil_append,legal]
  exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,g _⟩

theorem permitted (rs : List Branch) (w : Bits) (s : State) :
    legal s (compile rs w) := by
  induction rs generalizing s with
  | nil => exact trivial
  | cons a rs ih =>
    change legal s (a.jobs w++compile rs w)
    rw [Branch.jobs,List.append_assoc]
    apply available
    intro u
    apply available
    exact ih

theorem clock (b : Bool) (z : Nat) : (instruction b z).duration=81810 := by
  have g := (Job.geometry (a:=instruction b z) (s:=0) (Nat.zero_le _)).2.2
  change (instruction b z).duration+153*0=79956+1854*1 at g
  omega

theorem cost (b : Bool) (u : Fin 256) (rs : List Job) :
    time (program b u++rs)=327240+time rs := by
  simp only [program,List.cons_append,List.nil_append,time,clock,←Nat.add_assoc,Nat.reduceAdd]

theorem fixed (rs : List Branch) (w : Bits) :
    time (compile rs w)=654480*rs.length+69537 := by
  induction rs with
  | nil => simp [compile,time]
  | cons a rs ih =>
    change time (a.jobs w++compile rs w)=_
    rw [Branch.jobs,List.append_assoc,cost,cost,ih,List.length_cons]
    omega

def budget (rs : List Branch) := 654480*rs.length+69537

theorem detected (rs : List Branch) (s : State) (f : Accept) (w : Bits) (t : Nat) :
    detector.fires (run ((code s f (compile rs)).row w) t) ↔
      t=Turn.report (margin (budget rs)) (budget rs) ∧ f (execute w s rs)=true := by
  rw [Finite.correct s f (compile rs) w (permitted rs w s),fixed,computed]
  rfl

end Rule30.Grid.Revisit.Quart.Switch
