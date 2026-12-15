import Rule30.DoubleRelayFerryProgram

/-!
Until the first depletion each pair of slots reads the two input
flags and then copies the selected bit. The first unmatched unit
sets a direction. Later pairs use two inversions. This preserves
the actual direction bit, even after a one-cell intervention.
-/
namespace Rule30.Two.Ferry
open Recurrent Recurrent.Line Packet Plan.Packed Routing.Op
open Choice (code keep stage returned)

def Job.a : Job → Instruction
  | .pair x y => code x y
  | .send r _ => code r r

def Job.b : Job → Instruction
  | .pair _ _ => keep
  | .send r _ => code r r

def words : Nat → Job → Feedback.Pad.Letters
  | 0,_ => []
  | n+1,j => j.a::j.b::words n j.next

theorem size (n : Nat) (j : Job) : (words n j).length=2*n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [words,List.length_cons,List.length_cons,ih];omega

def line (n : Nat) (j : Job) (d : Nat) := Feedback.Pad.tape (words n j) d

structure Ready (r : Row) (n : Nat) (j : Job) (g : Bool) (d : Nat) : Prop where
  exactSize : n=j.left
  legal : At r (line n j d) (signal g)
  space : Feedback.Pad.Clear (words n j) d
  phase : d%8=4

variable {r : Row} {n d : Nat} {j : Job} {g : Bool}

theorem Ready.setup (a : Ready r (n+1) j g d) :
    Setup r (control j.b (line n j.next d)) j.a g := a.legal

theorem Ready.half (a : Ready r (n+1) j g d) (e : Bool) :
    Setup (stage r e) (line n j.next d) j.b (choose j.a (g ^^ e)) :=
  a.setup.write e

theorem Job.select (j : Job) (g f : Bool) :
    choose j.b (choose j.a g ^^ f)=(j.pick g ^^ f) := by
  cases j with
  | pair x y =>
    change choose keep (Choice.select x y g ^^ f)=_
    cases h : Choice.select x y g <;> cases f <;> simp [pick,h] <;> rfl
  | send r q => cases r <;> cases g <;> cases f <;> rfl

theorem Ready.feedback (a : Ready r (n+1) j g d) (e f : Bool) :
    Ready (returned r e f) n j.next (j.pick (g ^^ e) ^^ f) d := by
  have u := (a.half e).write f
  rw [Job.select] at u
  have l := a.space
  rw [words] at l
  exact ⟨by rw [Job.lower,← a.exactSize];omega,u,l.tail.tail,a.phase⟩

theorem Ready.next (a : Ready r (n+1) j g d) :
    Ready (frame r 80) n j.next (j.pick g) d := by
  simpa only [Bool.xor_false,Choice.returned_false] using a.feedback false false

theorem Ready.command (a : Ready r n j g d) : Has r (-19) 19 (opcode j.a) := by
  cases n with
  | succ n => exact a.setup.command
  | zero =>
    have h := a.exactSize
    have p : LeftEq r (Line.clock d Feedback.Wall.stripe) := a.legal.base
    have := a.space.long
    rw [show d=(d-1)+1 by omega,Line.clock] at p
    have q : j.a=keep := by
      cases j with
      | pair x y =>
        change 0=max x y at h
        obtain ⟨rfl,rfl⟩ : x=0 ∧ y=0 := by omega
        rfl
      | send k l =>
        change 0=k at h
        subst k;rfl
    rw [q]
    exact (readied safe p).1

private theorem flags (u : Instruction) (g : Bool) :
    let z := Choice.checkWord u.1 u.2 g
    u.1=(opcode u).testBit 6 ∧ u.2=(opcode u).testBit 8 ∧
    (word (signal g)).testBit 74=g ∧ (evolve z 4).testBit 3=u.2 ∧
    (evolve z 5).testBit 5=u.1 ∧ (evolve z 5).testBit 7=u.2 ∧
    (evolve z 5).testBit 87=(!g) ∧
    (evolve z 8).testBit 3=u.1 ∧ (evolve z 8).testBit 10=(!u.2) ∧
    (evolve z 8).testBit 87=g := by
  rcases u with ⟨v,w⟩
  decide +revert +kernel

theorem Ready.launch (a : Ready r n j g d) :
    r (-13)=j.a.1 ∧ r (-11)=j.a.2 ∧ r 74=g ∧ run r 4 72=g := by
  obtain ⟨v,w,p,_⟩ := flags j.a g
  exact ⟨(a.command 6 (by decide)).symm.trans v.symm,
    (a.command 8 (by decide)).symm.trans w.symm,
    (a.legal.data 74 (by decide)).symm.trans p,a.legal.output.2⟩

theorem Ready.checks (a : Ready r n j g d) :
    run r 5 (-9)=j.a.1 ∧ run r 5 (-7)=j.a.2 ∧ run r 5 73=(!g) ∧
    run r 8 (-8)=j.a.1 ∧ run r 8 (-1)=(!j.a.2) ∧ run r 8 76=g := by
  obtain ⟨_,_,_,_,p,q,s,u,v,w⟩ := flags j.a g
  have h := a.command.append a.legal.data
  have b := h.after (m:=100) 5 (by decide)
  have c := h.after (m:=100) 8 (by decide)
  exact ⟨(b 5 (by decide)).symm.trans p,(b 7 (by decide)).symm.trans q,
    (b 87 (by decide)).symm.trans s,(c 3 (by decide)).symm.trans u,
    (c 10 (by decide)).symm.trans v,(c 87 (by decide)).symm.trans w⟩

theorem Ready.response (a : Ready r (n+1) j g d) (e : Bool) :
    run (stage r e) 4 (-12)=j.b.2 ∧ run (stage r e) 4 72=choose j.a (g ^^ e) := by
  have b := a.half e
  have h := (b.command.append b.data).after (m:=100) 4 (by decide)
  have u := (flags j.b (choose j.a (g ^^ e))).2.2.2.1
  exact ⟨(h 3 (by decide)).symm.trans u,(At.output b).2⟩

end Rule30.Two.Ferry
