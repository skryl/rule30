import Rule30.BobbinRelayRailTwinStageTurnGatedParityHeadTrack

/-!
A local test at the tracked position, with no counter, target tick or absolute comparison.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def reads (y : Row) (z : Int) (p c : Bool) :=
  (List.range (span p)).all fun i => y (z+↑i) == (code p c).testBit i

def sense (x : Row) (a : Int) (t : Nat) (p c : Bool) :=
  reads (Rule30.run x t) (follow x a t) p c

def Front (x : Row) (a : Int) (t : Nat) (p c : Bool) :=
  sense x a t p c=true ∧
  (∀r<t,∀m b,sense x a r m b=false) ∧
  ∀m b,sense x a t m b=true → m=p ∧ b=c

variable {x y : Row} {z a : Int} {p c : Bool} {t : Nat}

theorem width (p : Bool) : span p≤14 := by cases p <;> decide

theorem localRead (h : ∀i : Nat,i<14 → x (z+↑i)=y (a+↑i)) (p c : Bool) :
    reads x z p c=reads y a p c ∧ move x z=move y a := by
  refine ⟨?_,?_⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [reads,List.all_eq_true,List.mem_range,beq_iff_eq]
    constructor <;> intro r i l
    · rw [←h _ (Nat.lt_of_lt_of_le l (width p)),r i l]
    rw [h _ (Nat.lt_of_lt_of_le l (width p)),r i l]
  have v (i : Nat) (l : i<5) := h i (by omega)
  have u := v 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero,Int.add_zero] at u
  rw [move,move,u,show x (z+1)=y (a+1) from v 1 (by decide),
    show x (z+2)=y (a+2) from v 2 (by decide),
    show x (z+3)=y (a+3) from v 3 (by decide),
    show x (z+4)=y (a+4) from v 4 (by decide)]

theorem reads_iff (e : Edge y z) : reads y z p c=true ↔ Packet y z p c := by
  simp only [reads,List.all_eq_true,List.mem_range,beq_iff_eq,Packet,e,true_and]

theorem observes (h : Edge x a) (r : First x t z p c) :
    Front x a t p c ∧ follow x a t=z := by
  have e := tracks h t
  have k := fixed e r.1.1
  subst z
  refine ⟨⟨(reads_iff e).mpr r.1,?_,?_⟩,rfl⟩
  · intro i m b d
    apply Bool.eq_false_iff.mpr
    intro s
    exact r.2 i m ⟨_,_,_,(reads_iff (tracks h i)).mp s⟩
  intro b d s
  exact (identified ((reads_iff e).mp s) r.1).2

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
