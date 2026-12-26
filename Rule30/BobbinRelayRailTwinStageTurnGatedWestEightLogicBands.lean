import Rule30.BobbinRelayRailTwinStageTurnGatedWestEightLogicBand

/-! Packed transition certificates for finite unions of register bands. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Bands
open Plan.Packed
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 32000000

def Live (ss : List Band) (w : Nat) := ∃s∈ss,s.Holds w

def matchesOne (s : Band) (c : Op) (r : Band) :=
  table (s.out c) (fun v => decide (v=r.low)) 8 0 &&&
  table (fun i => s.out c (i+8)) r.mask.testBit 9 0

def matchesAny (s : Band) (c : Op) : List Band → Nat
  | [] => 0
  | r::rs => matchesOne s c r ||| matchesAny s c rs

def test (s : Band) (c : Op) (rs : List Band) :=
  table (fun i => striped i 16) (fun v => !s.mask.testBit v) 9 0 |||
    matchesAny s c rs

def ok (ss : List Band) (c : Op) (rs : List Band) :=
  ss.all (fun s => decide (test s c rs=ones side))

variable {s r : Band} {ss rs : List Band} {c : Op} {w : Nat}

theorem singleton : Live [s] w ↔ s.Holds w := by simp [Live]

theorem one (h : s.Holds w) :
    (matchesOne s c r).testBit ((w>>>8)%side)=true ↔ r.Holds (transfer c w) := by
  have l := lane (w:=w>>>8) rfl
  have q (i : Nat) (a : i<9) :
      (s.out c (i+8)).testBit ((w>>>8)%side)=((transfer c w)>>>8).testBit i := by
    rw [Band.output c h rfl _ (by omega),Nat.testBit_shiftRight,Nat.add_comm]
  rw [matchesOne,Nat.testBit_and,
    look _ _ l 8 (transfer c w) (fun i a => Band.output c h rfl i (by omega)),
    look _ _ l 9 ((transfer c w)>>>8) q,Bool.and_eq_true,decide_eq_true_eq]
  rfl

theorem any (h : s.Holds w) (e : (matchesAny s c rs).testBit ((w>>>8)%side)=true) :
    Live rs (transfer c w) := by
  induction rs with
  | nil => simp [matchesAny] at e
  | cons r rs ih =>
    rw [matchesAny,Nat.testBit_or,Bool.or_eq_true] at e
    rcases e with f|f
    · exact ⟨r,List.mem_cons_self,(one h).mp f⟩
    obtain ⟨p,l,v⟩ := ih f
    exact ⟨p,List.mem_cons_of_mem _ l,v⟩

theorem advance (e : ok ss c rs=true) (h : Live ss w) :
    Live rs (transfer c w) := by
  obtain ⟨s,l,b⟩ := h
  have a := of_decide_eq_true (List.all_eq_true.mp e s l)
  have j := lane (w:=w>>>8) rfl
  have t : (test s c rs).testBit ((w>>>8)%side)=true := by
    rw [a,ones_bit,decide_eq_true j]
  rw [test,Nat.testBit_or,
    look _ _ j 9 (w>>>8) (fun i a => start rfl i (by omega)),
    show 2^9=512 by rfl,b.2,Bool.not_true,Bool.false_or] at t
  exact any b t

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.WestEight.Command.Logic.Bands
