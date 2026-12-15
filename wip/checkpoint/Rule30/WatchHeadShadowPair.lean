import Rule30.WatchHeadShadowCover

/-! At every sufficiently deep tap both control polarities
occur in the first fifteen ticks. At each later multiple of that
tap's spacing the same two positions in the cycle exchange roles. -/
namespace Rule30.HeadShadow
open Packet Plan.Packed Ruler HeadChip HeadFork
open HeadLift (beat drive belt Rail Quiet)
open Quad.Glider.Courier (Below paste)

variable {x : Row} {j : Int} {p : Nat} {e : Receiver} {i : Nat}

theorem two (h : Deck x j p blank) :
    Has x (j-466) 466 (packet (p+7)) := by
  have a : Has x (j-233) 233 (Card.pace.field p) := h.top
  have b : Has x (j-233-233) 233 (Card.pace.field (p+7)) := h.tail.top
  rw [show j-466=j-233-233 by omega,packet,cap,Card.samePhase _ (p:=p+7+8)
    (r:=p) (by omega)]
  exact b.append (by rw [show j-233-233+↑(233:Nat)=j-233 by omega];exact a)

theorem present (h : Deck x j p blank) (r : Int) (l : r+233<j) (b : Bool) :
    ∃ t<15,frame x t r=b ∧ Probe (frame x t) r := by
  let k := (j-r-234).toNat/233
  let a := j-233*↑k-466
  let z := (r-a).toNat
  have lo : a≤r := by unfold a k;omega
  have h' := active (two (skip h k)) z (by unfold z a k;omega) b
  rwa [show j-233*↑k-466+↑z=r by unfold z a k;omega] at h'

structure Pair (e : Receiver) (i : Nat) where
  choose : Bool → Spot e i
  soon : ∀ b,(choose b).u<15
  matchBit : ∀ b,frame e.seed (choose b).u (e.ray i)=b
  safe : ∀ b,(choose b).Safe

theorem paired (e : Receiver) (i : Nat) (l : e.width+233≤i) : Nonempty (Pair e i) := by
  have r := (e.bounded i).2
  have v := present e.leftDeck (e.ray i) (by omega)
  obtain ⟨u,a,b,c⟩ := v false
  obtain ⟨t,f,g,h⟩ := v true
  have p : 15≤Receiver.spacing i := by
    have := Nat.two_pow_pos i
    unfold Receiver.spacing
    omega
  let d : Spot e i := ⟨u,by omega,c⟩
  let z : Spot e i := ⟨t,by omega,h⟩
  refine ⟨⟨(fun y => if y then z else d),?_,?_,?_⟩⟩
  · intro y;cases y
    · exact a
    exact f
  · intro y;cases y
    · exact b
    exact g
  exact fun _ => Spot.safe _ (by omega)

namespace Pair

variable (v : Pair e i)

theorem different : (v.choose false).u≠(v.choose true).u := by
  intro a
  have b := v.matchBit false
  rw [a,v.matchBit] at b
  contradiction

theorem phase (b : Bool) : (v.choose b).phase=(v.choose b).u :=
  Nat.mod_eq_of_lt (v.soon _)

theorem level (b : Bool) (m : Nat) : (v.choose b).level m=2^i*m := by
  rw [Spot.level,Nat.div_eq_of_lt (v.soon _),Nat.add_zero]

theorem bit (b : Bool) (m : Nat) :
    (v.choose b).bit m=(b ^^ decide (m%2=1)) := by rw [Spot.bit,v.matchBit]

theorem read (m : Nat) (h : Below x (e.phase (2^i*m)) e.j) (b : Bool) :
    Uses (frame x (v.choose b).u) (e.ray i) (b ^^ decide (m%2=1))
      (v.choose b).kind := by
  rw [←v.level b m] at h
  have l := (v.choose b).operate (v.safe b) h
  rwa [v.phase,v.bit] at l

theorem preserve (m : Nat) (h : Below x (e.phase (2^i*m)) e.j) (b : Bool)
    (t w : Nat) (l : t≤(v.choose b).u+3) :
    e.decodeAt t i 0 (frame x t) w=(2^i*m)%2^w := by
  rw [←v.level b m] at h
  have f := (v.choose b).keep (v.safe b) h t w (by rw [v.phase];exact l)
  rwa [Nat.div_eq_of_lt (v.soon _),v.level] at f

end Pair

end Rule30.HeadShadow
