import Rule30.TransitRouterGate

/-!
Use the program cell itself as a new scanner source. Start at an
enabled output. Blank cells below the source can be replaced by a
further stage or by ordinary scanner memory.
-/
namespace Rule30.Transit.Router.Base
open Ruler Panel
open HeadContact (Train)
open Junction (odd)

variable (s : Base) (b : Bool)

def clipped : Row := fun k =>
  if s.q≤k then frame (s.pre b) 1 k else false

theorem keep : Matches (s.clipped b) (frame (s.pre b) 1) (s.q-1) :=
  fun _ h => if_pos (by omega)

theorem starts : s.clipped b s.q=true := by
  have z := s.output b 0
  rw [Nat.mul_zero,Nat.zero_add] at z
  exact (s.keep b _ (by omega)).trans z

theorem complete : Matches (frame (s.clipped b) (2*s.p)) (s.clipped b) (s.q-1) := by
  have v := (s.keep b).time (2*s.p)
  rw [← add,Nat.add_comm,add] at v
  exact (v.join ((s.restored b).time _)).join (s.keep b).swap

def child : Base where
  e := {
    seed := s.clipped b
    site := s.q
    period := 2*s.p
    active := Nat.mul_pos (by decide) s.positive
    start := ⟨s.starts b,fun _ v => if_neg (by omega)⟩
    ready := fun _ h => s.complete b _ (by omega) }
  z := s.z+s.i+1
  clock := by
    change 2*s.p=2^(s.z+s.i+1+1)
    rw [Nat.pow_succ,s.power,Nat.mul_comm]

theorem child_site : (s.child b).e.site=s.q := rfl

theorem child_period : (s.child b).e.period=2*s.p := rfl

theorem child_rate :
    (s.child b).e.period=2*s.e.period ∨ (s.child b).e.period=4*s.e.period := by
  rw [s.child_period]
  have h := s.length
  omega

def Live (x : Row) (t : Nat) := Matches x (frame (s.child b).e.seed t) (s.q-1)

theorem live (t : Nat) : s.Live b (frame (s.child b).e.seed t) t := .refl _ _

namespace Live
variable {s b} {x : Row} {t : Nat}

theorem time (h : s.Live b x t) (u : Nat) : s.Live b (frame x u) (t+u) := by
  rw [Live,add]
  exact Matches.time h _

theorem pre (h : s.Live b x t) :
    Matches x (frame (s.pre b) (t+1)) (s.q-1) := by
  rw [Nat.add_comm,add]
  exact Matches.join h ((s.keep b).time t)

theorem parent (h : s.Live b x t) :
    Matches x (frame s.e.seed (s.stage b+1+t)) s.q := by
  rw [Nat.add_assoc,Nat.add_comm 1]
  exact fun k l => (h.pre k (by omega)).trans (s.control b _ _ l)

theorem suffix (h : s.Live b x t) :
    Matches x (frame s.e.seed (s.stage b+1+t)) (s.e.site-1) :=
  fun k u => h.parent k (by have := s.below;unfold q;omega)

theorem before (h : s.Live b x t) {n : Nat} (ht : t+1=s.p*n) :
    x (s.j+1)=false ∧ x s.j=(!b ^^ odd n) ∧ x s.q=b ∧
      frame x 1 s.q= !odd n ∧ Matches x (frame s.e.seed s.r) s.j := by
  have v := h.pre
  rw [ht] at v
  have m : Matches x (frame s.e.seed s.r) s.j :=
    fun k l => (v k (by unfold q;omega)).trans (s.template b n k l)
  obtain ⟨u,d,k⟩ := s.inputs b n
  have z := v.time 1
  rw [← add] at z
  exact ⟨(v _ (by unfold q;omega)).trans u,(v _ (by unfold q;omega)).trans d,
    (v _ (by omega)).trans k,(z _ (by omega)).trans (s.output b n),m⟩

theorem activation (h : s.Live b x t) (a : (s.child b).e.period ∣ t+1) :
    x (s.j+1)=false ∧ x s.j= !b ∧ x s.q=b ∧ frame x 1 s.q=true := by
  obtain ⟨k,u⟩ := a
  rw [s.child_period,Nat.mul_comm 2,Nat.mul_assoc] at u
  have c := h.before u
  simpa only [odd,show 2*k%2=0 by omega,decide_eq_false (by decide : ¬0=1),
    Bool.xor_false,Bool.not_false] using
    (show _ ∧ _ ∧ _ ∧ _ from ⟨c.1,c.2.1,c.2.2.1,c.2.2.2.1⟩)

end Live
end Rule30.Transit.Router.Base
