import Rule30.BobbinRelayRailTwentyThreeStrikeCell
import Rule30.BobbinRelayRailTwentyThreeResetWave

/-! The finite converter that destroys the period-23 clock must reach the two command rails of every stored operand. At this contact the data and the entire region beyond it are still intact. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

def active (k : Nat) (a : Data) := Reset.patch k a 1281

theorem same (k : Nat) (a : Data) : ∀z≤0,active k a z=idle a z :=
  fun z h => Reset.common k a 1281 z (by unfold Reset.cut Reset.east;omega)

theorem early (k : Nat) (a : Data) (i t : Nat) (u : t≤23*k+186*i) :
    intact (active k a) a i t := by
  have w (d : Int) (l : d≤2) : sample (active k a) i t d=sample (idle a) i t d := by
    unfold sample frame
    apply light_cone
    intro z _ h
    exact Reset.common k a 1281 z (by unfold pin at h;unfold Reset.cut Reset.east;omega)
  rw [intact,command,command,w 1 (by decide),w 2 (by decide)]

variable {x : Row} {a : Data} {i t k : Nat}

theorem downstream (e : ∀z≤0,x z=idle a z) (p : ∀u<t,intact x a i u) :
    Watch.probe x i t=Watch.expected a i t := by
  rw [←Watch.correct]
  funext d
  have g := shield e p (-166-↑d.val) (by omega)
  rw [sample,sample,show pin i+(-166-↑d.val)=0-372*↑i-171-↑d.val by unfold pin;omega] at g
  exact g

theorem firstOf (q : ¬intact x a i t) :
    ∃u≤t,Contact x a i u := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : ∀u<t,intact x a i u
    · exact ⟨t,Nat.le_refl _,q,e⟩
    have w : ∃u<t,¬intact x a i u := by
      apply Classical.byContradiction
      intro no
      exact e (fun u l => Classical.byContradiction (fun g => no ⟨u,l,g⟩))
    obtain ⟨u,l,g⟩ := w
    obtain ⟨v,h,b⟩ := ih u l g
    exact ⟨v,by omega,b⟩

theorem first (k : Nat) (a : Data) (i : Nat) :
    ∃t,23*k+186*i<t ∧ t<Reset.limit k i ∧ Contact (active k a) a i t := by
  obtain ⟨v,_,h,w,_⟩ := Reset.first k a i
  have q : ∃u<v,¬intact (active k a) a i u := by
    apply Classical.byContradiction
    intro no
    have r := downstream (i:=i) (t:=v) (same k a)
      (fun z d => Classical.byContradiction (fun p => no ⟨z,d,p⟩))
    have g := w.hit
    rw [active] at r
    rw [r,Watch.expected,Watch.quiet] at g
    contradiction
  obtain ⟨u,l,b⟩ := q
  obtain ⟨t,d,g⟩ := firstOf b
  exact ⟨t,Nat.lt_of_not_ge (fun f => g.changed (early k a i t f)),by omega,g⟩

theorem Contact.spacing (h : Contact (active k a) a i t)
    {u : Nat} (q : Contact (active k a) a (i+1) u) : t+186≤u := by
  have b := h.later (Nat.lt_succ_self _) (same k a) q
  omega

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike
