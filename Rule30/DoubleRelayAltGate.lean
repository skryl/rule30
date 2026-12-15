import Rule30.DoubleRelayLoop

/-!
Program the second opcode independently of the unary rails.
An arbitrary mask on the current physical job can add one inversion
to the selector update. The rails are unchanged by that choice and
by independent selector changes at either of the two slots.
-/
namespace Rule30.Two.RelayTrack
open Recurrent Recurrent.Line Packet Plan.Packed Routing.Op
open Choice (code keep stage returned board center distance)
open Ferry (Job payRow receiver)

abbrev Mask := Job → Bool

def second (m : Mask) (j : Job) : Instruction :=
  if m j then (j.b.2,j.b.1) else j.b

def pick (m : Mask) (j : Job) (g : Bool) := j.pick g ^^ m j

def words (m : Mask) : Nat → Job → Feedback.Pad.Letters
  | 0,_ => []
  | n+1,j => j.a::second m j::words m n j.next

theorem size (m : Mask) (n : Nat) (j : Job) : (words m n j).length=2*n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [words,List.length_cons,List.length_cons,ih];omega

def line (m : Mask) (n : Nat) (j : Job) (d : Nat) := Feedback.Pad.tape (words m n j) d

structure Ready (m : Mask) (r : Row) (n : Nat) (j : Job) (g : Bool) (d : Nat) : Prop where
  exactSize : n=j.left
  legal : At r (line m n j d) (signal g)
  space : Feedback.Pad.Clear (words m n j) d
  phase : d%8=4

variable {r : Row} {n d : Nat} {j : Job} {g : Bool} {m : Mask}

theorem Ready.setup (a : Ready m r (n+1) j g d) :
    Setup r (control (second m j) (line m n j.next d)) j.a g := a.legal

theorem Ready.half (a : Ready m r (n+1) j g d) (e : Bool) :
    Setup (stage r e) (line m n j.next d) (second m j) (choose j.a (g ^^ e)) :=
  a.setup.write e

theorem select (m : Mask) (j : Job) (g f : Bool) :
    choose (second m j) (choose j.a g ^^ f)=(pick m j g ^^ f) := by
  rw [pick,show (j.pick g ^^ m j ^^ f)=(j.pick g ^^ f ^^ m j) by
    cases m j <;> cases j.pick g <;> cases f <;> rfl,← j.select]
  generalize (choose j.a g ^^ f)=b
  rw [second]
  generalize m j=k
  cases j with
  | pair => cases k <;> cases b <;> rfl
  | send r => cases r <;> cases k <;> cases b <;> rfl

theorem Ready.feedback (a : Ready m r (n+1) j g d) (e f : Bool) :
    Ready m (returned r e f) n j.next (pick m j (g ^^ e) ^^ f) d := by
  have u := (a.half e).write f
  rw [select] at u
  have l := a.space
  rw [words] at l
  exact ⟨by rw [Job.lower,← a.exactSize];omega,u,l.tail.tail,a.phase⟩

theorem Ready.next (a : Ready m r (n+1) j g d) :
    Ready m (frame r 80) n j.next (pick m j g) d := by
  simpa only [Bool.xor_false,Choice.returned_false] using a.feedback false false

theorem Ready.command (a : Ready m r n j g d) : Has r (-19) 19 (opcode j.a) := by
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
    (word (signal g)).testBit 74=g ∧ (evolve z 4).testBit 89=g ∧ (evolve z 4).testBit 3=u.2 ∧
    (evolve z 5).testBit 5=u.1 ∧ (evolve z 5).testBit 7=u.2 ∧
    (evolve z 5).testBit 87=(!g) ∧
    (evolve z 8).testBit 3=u.1 ∧ (evolve z 8).testBit 10=(!u.2) ∧
    (evolve z 8).testBit 87=g := by
  rcases u with ⟨v,w⟩
  decide +revert +kernel

theorem Ready.launch (a : Ready m r n j g d) :
    r (-13)=j.a.1 ∧ r (-11)=j.a.2 ∧ r 74=g ∧ run r 4 72=g := by
  obtain ⟨v,w,p,_⟩ := flags j.a g
  exact ⟨(a.command 6 (by decide)).symm.trans v.symm,
    (a.command 8 (by decide)).symm.trans w.symm,
    (a.legal.data 74 (by decide)).symm.trans p,a.legal.output.2⟩

theorem Ready.checks (a : Ready m r n j g d) :
    run r 5 (-9)=j.a.1 ∧ run r 5 (-7)=j.a.2 ∧ run r 5 73=(!g) ∧
    run r 8 (-8)=j.a.1 ∧ run r 8 (-1)=(!j.a.2) ∧ run r 8 76=g := by
  obtain ⟨_,_,_,_,_,p,q,s,u,v,w⟩ := flags j.a g
  have h := a.command.append a.legal.data
  have b := h.after (m:=100) 5 (by decide)
  have c := h.after (m:=100) 8 (by decide)
  exact ⟨(b 5 (by decide)).symm.trans p,(b 7 (by decide)).symm.trans q,
    (b 87 (by decide)).symm.trans s,(c 3 (by decide)).symm.trans u,
    (c 10 (by decide)).symm.trans v,(c 87 (by decide)).symm.trans w⟩

theorem Ready.response (a : Ready m r (n+1) j g d) (e : Bool) :
    run (stage r e) 4 (-12)=(second m j).2 ∧ run (stage r e) 4 72=choose j.a (g ^^ e) := by
  have b := a.half e
  have h := (b.command.append b.data).after (m:=100) 4 (by decide)
  have u := (flags (second m j) (choose j.a (g ^^ e))).2.2.2.2.1
  exact ⟨(h 3 (by decide)).symm.trans u,(At.output b).2⟩

theorem Ready.at4 (a : Ready m r n j g d) :
    run (board r n d) 4 (center n d+74)=g ∧ run (board r n d) 4 (center n d+72)=g := by
  have h := (a.command.append a.legal.data).after (m:=100) 4 (by decide)
  rw [Choice.positioned,Choice.positioned]
  exact ⟨(h 89 (by decide)).symm.trans (flags j.a g).2.2.2.1,a.launch.2.2.2⟩


theorem Ready.early (a : Ready m r n j g d) {t : Nat} (l : t≤1040*n) :
    ¬Feedback.Wall.detector.fires (run (board r n d) t) := by
  have e := Feedback.Pad.silent (r:=r) (qs:=words m n j) a.legal.base a.space
    (t:=t) (by rw [size];omega)
  rwa [size,show Feedback.Pad.width (2*n) d=distance n d by
    unfold Feedback.Pad.width distance;omega] at e

theorem Ready.terminal (a : Ready m r 0 j g d) (t : Nat) :
    Feedback.Wall.detector.fires (run (board r 0 d) t) ↔ t=13*d+4 ∧ g=false := by
  have p : Choice.Ready r 0 0 0 g d := ⟨rfl,a.legal,a.space,a.phase⟩
  simpa only [Choice.time,distance,Nat.mul_zero,Nat.zero_add] using p.endClock t

private theorem report (r : Row) (n d : Nat) (i : Int) :
    payRow r n d false (center (n+1) d-240+i)=run (Choice.stage r false) 4 i := by
  rw [Choice.stage_false]
  unfold frame
  rw [payRow,if_neg (by decide)]
  rw [translate,← run_add,show center (n+1) d-240+i=center (n+1) d+(i-240) by omega,
    Choice.positioned]
  rfl

theorem Ready.chosen (a : Ready m r (n+1) j g d) (f : Bool) :
    let z := payRow r n d f
    let c := center (n+1) d
    z (c-168)=(choose j.a g ^^ f) ∧ z (c-252)=(second m j).2 ∧ receiver z c=(pick m j g ^^ f) := by
  have h := report r n d 72
  have u := report r n d (-12)
  obtain ⟨p,q⟩ := a.response false
  rw [q,Bool.xor_false,show center (n+1) d-240+72=center (n+1) d-168 by omega] at h
  rw [p,show center (n+1) d-240+(-12)=center (n+1) d-252 by omega] at u
  have b : payRow r n d f (center (n+1) d-168)=(choose j.a g ^^ f) ∧
      payRow r n d f (center (n+1) d-252)=(second m j).2 := by
    cases f
    · exact ⟨by rw [Bool.xor_false,h],u⟩
    have diff := (Ferry.isolated r n d (center (n+1) d-168)).mpr rfl
    have s : payRow r n d true (center (n+1) d-252)=(second m j).2 := by
      rw [← u];exact Decidable.byContradiction (fun e => by have := (Ferry.isolated r n d _).mp e;omega)
    rw [h] at diff
    exact ⟨by cases w : choose j.a g <;> simp [w] at diff ⊢ <;> exact diff,s⟩
  dsimp only
  refine ⟨b.1,b.2,?_⟩
  rw [receiver,b.1,b.2,← select m j g f]
  have e (x : Bool) : (x ^^ !(second m j).2)=choose (second m j) x := by
    rw [second]
    generalize m j=v0
    cases j with
    | pair => cases v0 <;> cases x <;> rfl
    | send k => cases k <;> cases v0 <;> cases x <;> rfl
  exact e _

end Rule30.Two.RelayTrack
