import Rule30.GridRevisitVisitQuadPulseBeatMeetEchoForkStock

/-!
The first output pulse train is present from tick zero. Even an active clear emits exactly fourteen standard pulses before its new marker.
-/
namespace Rule30.Grid.Revisit.Visit
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel Field Saturate
open TwentyThree.ArrayBit.Parallel.Ripple (history)
open Arithmetic (Unitriangular Transform)
set_option maxHeartbeats 13000000
set_option maxRecDepth 8000
set_option Elab.async false

namespace Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork
open Twin.Stage

variable {x s : Tape} {n i : Nat} {u v a : Bool}

namespace Header

private theorem prefixHead (hn : 2≤n) (h : Future x n (head a)) (d : drop x n=load u v s) :
    Future x (n+34) (head true) := by
  obtain ⟨r,b⟩ := Stage.unpack (w:=(word u v).testBit) (l:=20)
    (s:=Rec.concat (0x3e28 : Nat).testBit 14 s) d
  have z : examine 18 (word u v) (trace x n 4) (head a) (head true)=true := by
    rw [past_irrelevant (u:=head a) (by cases a <;> decide) _ _ _ []]
    cases a <;> cases u <;> cases v <;> decide +kernel
  have f := examine_ok (l:=18) hn r rfl h z
  obtain ⟨w,_⟩ := Stage.unpack b
  have l : examine 12 0x3e28 (trace x (n+20) 4) (head true) (head true)=true := by
    rw [past_irrelevant (u:=head true) (by decide) _ _ _ []]
    decide +kernel
  rw [show n+34=n+20+(12+2) by omega]
  exact examine_ok (l:=12) (by omega) w rfl f l

theorem initial (hn : 2≤n) (h : Future x n (head a)) (d : drop x n=load u v s)
    (a0 : fire u v=true) : Distance x (n+34) 1 := by
  have e : RingScan.replace (steps x 6) (n+16) true=steps x 6 := by
    funext j
    rw [RingScan.replace]
    split
    · subst j; exact ((gate hn h d).trans a0).symm
    rfl
  obtain ⟨w,_⟩ := folded hn h d
  have t := leading hn h d
  dsimp only at t w
  rw [e] at t w
  have k : examine 12 0x3c62 (trace (steps x 6) (n+20) 4) touch (digits "201220")=true := by
    rw [trace];cases state (steps x 6) (n+20) <;> rfl
  have f := examine_ok (l:=12) (by omega : 2≤n+20) w rfl t k
  have z : Future x (n+34) (head true++digits "201220") := (prefixHead hn h d).join f
  exact z

end Header

theorem clear (hn : 2≤n) (f : Future x n (head a)) (d : drop x n=load u v s)
    (r : fire u v=true) : Running x (n+262) 14 false := by
  have a : drop x (n+34)=prefixTape tail (reserve 14 s) := by
    rw [show n+34=n+(20+14) by omega,Rec.split,d,load,Rec.split,Rec.tail,Rec.tail]; rfl
  have e : RingScan.replace (steps x 6) (n+16) true=steps x 6 := by
    funext j
    rw [RingScan.replace]
    split
    · subst j; exact ((gate hn f d).trans r).symm
    rfl
  have z := issue hn f d
  dsimp only at z
  rw [e,←steps_add] at z
  obtain ⟨g,y⟩ := packet reset (by omega) ⟨z.1⟩ z.2
  have q : Distance x (n+34+Field.width tail) 1 := by
    have p := Header.initial (s:=more s) hn f d r
    rw [Distance] at p ⊢
    exact Field.across p z.2
  rw [show n+262=n+34+Field.width tail by rfl]
  constructor
  · change Distance x _ (1+13)
    rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*1),Profile.join,reverse_cancel,
      show trace _ _ _=_ from g,show trace _ _ _=_ from q,Nat.add_comm 1 13,append_train]
  rw [show 12*14=12+12*13 by rfl,steps_add]
  exact y

theorem normal (hn : 2≤n) (h : Future x n ((stack i).reverse++fence))
    (d : drop x n=load u v s) :
    Running x (n+262) (14+(if fire u v then 0 else i)) (!fire u v) ∧
    drop x (n+262)=reserve 14 s := by
  have a : drop x (n+34)=prefixTape tail (reserve 14 s) := by
    rw [show n+34=n+(20+14) by omega,Rec.split,d,load,Rec.split,Rec.tail,Rec.tail]; rfl
  have b : drop x (n+262)=reserve 14 s := by
    rw [show n+262=n+34+Field.width tail by rfl]
    exact Field.endStock a
  refine ⟨?_,b⟩
  cases r : fire u v with
  | false =>
    have u0 : u=false := by cases u <;> first | rfl | contradiction
    have v1 : v=true := by cases v <;> first | rfl | cases u <;> contradiction
    subst u v
    change drop x n=prefixTape core (reserve 14 s) at d
    obtain ⟨p,z⟩ := Live.split h
    rw [Fifteen.At,stack,Field.train_size] at p
    rw [stack,Field.train_size] at z
    have t : drop (steps x (12*i)) n=prefixTape core (fillTrace (stack i) (reserve 14 s)) := by
      rw [Repeat.before,p,d];exact shiftStock _ _ _
    obtain ⟨g,y⟩ := packet pass hn ⟨z⟩ t
    change Running x (n+Field.width core) (14+i) true
    rw [Nat.add_comm 14 i]
    constructor
    · rw [Distance,Nat.mul_add,steps_add,Nat.add_comm (12*i),Profile.join,reverse_cancel,
        show trace _ _ _=_ from g,Field.across p t,Nat.add_comm i 14,append_train]
    rw [Nat.mul_add,steps_add];exact y
  | true => exact clear hn (lead h) d r

end Quad.Pulse.Beat.Toggle.Meet.Lane.Echo.Fork

end Rule30.Grid.Revisit.Visit
