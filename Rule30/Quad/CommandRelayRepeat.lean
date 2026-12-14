import Rule30.Quad.CommandRelayTrace

/-!
At every cycle each reload remains a genuine data read. Its raw
answer determines the input flag of the following implication.
The exact identities of the archived operands are separate results
for the first cycle.
-/
namespace Rule30.Quad.Command.Stream
open Motion (Tape)
open Compact (Suffix)
open Fresh (assign)

def Supplied (x : Row) (v : Tape) := ∃ p a, Input x v p ∧ Suffix x 1 a

def Link.Live (l : Link) (x : Row) :=
  let y := run x l.time
  let r := run y l.wait
  l.Readback y (r 7) (run y l.rest 7) ∧
  ∀ d, run (assign r 7 d) 8 1=d

variable {l : Link} {x : Row} {s : List Op} {v : Tape}

theorem Link.returns (w : l.sound) (o : s.head?=some .imply)
    (h : Supplied x (wire (l.script++s) v)) :
    l.Live x ∧ Supplied (run x l.span) (wire s v) := by
  obtain ⟨p,a,h,t⟩ := h
  rw [linked] at h
  constructor
  · cases s with
    | nil => contradiction
    | cons op s =>
      have e : op=.imply := Option.some.inj o
      subst op
      rw [script,linked,wire] at h
      have u := l.recorded h t (run x 8 1)
      rw [l.real rfl] at u
      have b := u.2.1
      have z := u.2.2
      have endBit := packed b z
      rw [get,linked,wire] at b
      have nextBit := packed b z
      have y := held w.1 b
      exact ⟨readback w u.2.1 z (nextBit 6) (endBit 6),fun d => (y.set d).1⟩
  obtain ⟨r,k⟩ := passage h
  exact ⟨r,_,k,packed h t⟩

end Rule30.Quad.Command.Stream

namespace Rule30.Quad.Command.Relay
open Stream
open Compact (Suffix Last)

def Cycle (x : Row) :=
  Input x P.wire true ∧
  l0.Live (run x 5984) ∧ l1.Live (run x 20128) ∧
  l2.Live (run x 37808) ∧ l3.Live (run x 57392) ∧
  (∀ t<78880, Pair.detector.fires (run x t) ↔ t=78336 ∧ run x 78072 1=false) ∧
  Input (run x 78880) P.wire true

variable {x : Row} {a : Nat}

theorem operating (h : Input x P.wire true) (s : Suffix x 1 a) : Cycle x := by
  have start := h
  rw [cyclic,schedule,linked] at h
  obtain ⟨p,g⟩ := passage h
  have q := packed h s
  rw [show prelude.length*272=5984 by rfl] at g q
  have t : Supplied (run x 5984) (wire links P.wire) := ⟨p,_,g,q⟩
  obtain ⟨z,u⟩ := Link.returns sound.1 (s:=next) (v:=P.wire) rfl t
  rw [←run_add,show 5984+l0.span=20128 by decide +kernel] at u
  obtain ⟨k,w⟩ := Link.returns sound.2.1 (s:=second) (v:=P.wire) rfl u
  rw [←run_add,show 20128+l1.span=37808 by decide +kernel] at w
  obtain ⟨d,r⟩ := Link.returns sound.2.2.1 (s:=third) (v:=P.wire) rfl w
  rw [←run_add,show 37808+l2.span=57392 by decide +kernel] at r
  have f := (Link.returns sound.2.2.2 (s:=finish) (v:=P.wire) rfl r).1
  exact ⟨start,z,k,d,f,monitor start,round start⟩

theorem recurring (h : Input x P.wire true) (s : Suffix x 1 a) (n : Nat) :
    Cycle (run x (n*78880)) ∧
    Suffix (run x (n*78880)) 1 (history P a (290*n)) := by
  have z := whole h s (290*n)
  rw [show 290*n*272=n*78880 by omega] at z
  exact ⟨operating (cycles h n) z,z⟩

theorem growingWord (p q : Bool) (n : Nat) :
    let a := history P (Pair.entry p q) (290*n)
    Cycle (run (initial p q) (n*78880)) ∧
    Suffix (run (initial p q) (n*78880)) 1 a ∧ Last a (61+n*78880) := by
  have h : Input (initial p q) P.wire true := prepared _ _ _
  have s := (begin p q).2
  have z := recurring h s n
  have u : Last (Pair.entry p q) 61 := (Pair.indefinite p q 0).2.2
  have k := growing h s u (290*n)
  rw [show 290*n*272=n*78880 by omega] at k
  exact ⟨z.1,z.2,k⟩

theorem after (t : Nat) : experiment (78880+t)=run (experiment 78880) t := by
  rw [experiment,experiment,if_neg (by omega),if_neg (by decide),←run_add,
    show 78880+t-7616=78880-7616+t by omega]

theorem both (n : Nat) :
    let t := 78880+n*78880
    Cycle (run (initial true true) t) ∧ Cycle (experiment t) ∧
    Rightmost (run (initial true true) t) (experiment t) (72889+↑(n*78880)) := by
  have a := (growingWord true true (n+1)).1
  rw [Nat.succ_mul,Nat.add_comm] at a
  have b := (recurring continued.1 continued.2 n).1
  rw [←after] at b
  have d := different (71264+n*78880)
  rw [show 7616+(71264+n*78880)=78880+n*78880 by omega,
    show (1625:Int)+↑(71264+n*78880)=72889+↑(n*78880) by omega] at d
  exact ⟨a,b,d⟩

end Rule30.Quad.Command.Relay
