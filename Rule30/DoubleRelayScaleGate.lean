import Rule30.DoubleRelayScaleInput

/-!
A common DECJZ X instruction has two separate physical outputs.
One bit records the side occupied by the surplus, the other is
the X-zero signal. Reversing just the latter leaves the occupied
side bit intact and selects the opposite arithmetic path.
-/
namespace Rule30.Two.RelayScale
open Choice (board center distance)
open Ferry (payRow receiver)
open Recurrent Recurrent.Line Packet

variable {r : Row} {n q d : Nat} {g : Bool} {j : Task}

private theorem flags (v w g : Bool) :
    let z := evolve (Choice.checkWord v w g) 4
    z.testBit 3=w ∧ z.testBit 89=g := by decide +revert +kernel

theorem taps (a : Ready r n j g d) :
    let z := run (board r n d) 4
    let c := center n d
    z (c-12)=j.raw.a.2 ∧ z (c+74)=g ∧ z (c+72)=g := by
  have h := (a.command.append a.legal.data).after (m:=100) 4 (by decide)
  obtain ⟨u,v⟩ := flags j.raw.a.1 j.raw.a.2 g
  dsimp only
  rw [show center n d-12=center n d+(-12) by omega,
    Choice.positioned,Choice.positioned,Choice.positioned]
  exact ⟨(h 3 (by decide)).symm.trans u,(h 89 (by decide)).symm.trans v,a.launch.2.2.2⟩

def flip (r : Row) (n d : Nat) (e : Bool) :=
  let z := run (board r (n+1) d) 4
  if e then toggle z (center (n+1) d+72) else z

theorem single (r : Row) (n d : Nat) (i : Int) :
    flip r n d true i≠flip r n d false i ↔ i=center (n+1) d+72 := toggle_one _ _ _

theorem flip_resume (r : Row) (n d : Nat) (e : Bool) :
    run (flip r n d e) 1036=board (Choice.returned r e false) n d := by
  cases e
  · simp only [flip,Bool.false_eq_true,if_false,← run_add,show 4+1036=1040 by decide,
      Choice.turn,Choice.returned_false]
  exact Choice.resumed r n d false

theorem test (a : Ready r (n+1) (.send 0 q) g d) (e : Bool) :
    let z := flip r n d e
    let c := center (n+1) d
    z (c+74)=g ∧ z (c+72)=(decide ((branch q g).x=0) ^^ e) ∧
    Ready (Choice.returned r e false) n (.scale q 0) (z (c+72)) d ∧
    View ((Task.scale q 0).source (z (c+72))) (run z 1036) := by
  have h := a.feedback e false
  rw [Bool.xor_false,Task.lower _ (by rw [← a.exactSize];omega)] at h
  have v : Ready (Choice.returned r e false) n (.scale q 0) (g ^^ e) d := h
  obtain ⟨_,p,w⟩ := taps a
  have u : flip r n d e (center (n+1) d+74)=g ∧ flip r n d e (center (n+1) d+72)=(g ^^ e) := by
    cases e <;> simp [flip,toggle,w,p]
  dsimp only
  rw [u.1,u.2,show decide ((branch q g).x=0)=g by cases g <;> simp [branch],flip_resume]
  exact ⟨rfl,rfl,v,.start v⟩

def later (z : Row) (c : Int) := (!z (c-167)) ^^ !z (c-247)

private theorem at5 (r : Row) (n d : Nat) (i : Int) :
    run (payRow r n d false) 1 (center (n+1) d-240+i)=run (Choice.stage r false) 5 i := by
  rw [Choice.stage_false]
  unfold frame
  rw [payRow,if_neg (by decide),translate,← run_add,← run_add,
    show center (n+1) d-240+i=center (n+1) d+(i-240) by omega,Choice.positioned]
  rfl

private theorem signals (v w g : Bool) :
    let z := evolve (Choice.checkWord v w g) 5
    z.testBit 7=w ∧ z.testBit 87=(!g) := by decide +revert +kernel

private theorem reverseWire (z : Row) (c : Int) :
    later (run (toggle z (c-168)) 1) c=(later (run z 1) c ^^ true) := by
  have e : run (toggle z (c-168)) 1 (c-167)=(!run z 1 (c-167)) := by
    simp only [run,Rule30.step,localRule,toggle,show c-167-1=c-168 by omega,
      if_true,if_neg (show c-167≠c-168 by omega),if_neg (show c-167+1≠c-168 by omega)]
    cases z (c-168) <;> cases z (c-167) <;> cases z (c-167+1) <;> rfl
  have l : run (toggle z (c-168)) 1 (c-247)=run z 1 (c-247) := by
    apply light_cone
    intro i _ hi
    rw [toggle,if_neg (by omega)]
  rw [later,later,e,l];simp

private theorem report5 {j : Instruction} {s : Row} (w : Setup r s j g) :
    run r 5 73=(!g) ∧ run r 5 (-7)=j.2 := by
  have h := (w.command.append w.data).after (m:=100) 5 (by decide)
  obtain ⟨u,p⟩ := signals j.1 j.2 g
  exact ⟨(h 87 (by decide)).symm.trans p,(h 7 (by decide)).symm.trans u⟩

private theorem edited (r : Row) (n d : Nat) :
    payRow r n d true=toggle (payRow r n d false) (center (n+1) d-168) := by
  simp only [payRow,Choice.edit,Choice.site,Choice.delay,Bool.false_eq_true,if_true,if_false,
    Nat.mul_zero,Nat.zero_add,Nat.sub_zero,Int.sub_eq_add_neg]

theorem later_eq (a : Ready r (n+1) j g d) (f : Bool) :
    later (run (payRow r n d f) 1) (center (n+1) d)=(j.raw.pick g ^^ f) := by
  obtain ⟨u,p⟩ := report5 (a.half false)
  have v := (at5 r n d 73).trans u
  have t := (at5 r n d (-7)).trans p
  rw [show center (n+1) d-240+73=center (n+1) d-167 by omega,Bool.xor_false] at v
  rw [show center (n+1) d-240+(-7)=center (n+1) d-247 by omega] at t
  have b : later (run (payRow r n d false) 1) (center (n+1) d)=j.raw.pick g := by
    have l := a.chosen false
    dsimp only at l
    rw [← Bool.xor_false (j.raw.pick g),← l.2.2,Ferry.receiver,l.1,l.2.1,later,v,t]
    simp
  cases f
  · rw [b,Bool.xor_false]
  rw [edited,reverseWire,b]

end Rule30.Two.RelayScale
