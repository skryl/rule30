import Rule30.PentaTollSwiftBootSignal

/-! Only live western echoes remain. No condition on the
eastern medium is imposed during the initial queue sweep.
All outgoing bits, including low ones, return to the physical
register three times if the live pickups are correct. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot
open Literal (Token)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def Returns (w : List Token) (x : Row) :=
  ∀k,delay w≤k → listen k=true →
    run x (417222*(Nine.fixed.period/3+k)-344) 220=voice x k

def Copies (w : List Token) (x : Row) :=
  ∀k,delay w≤k → ∀r,r<3 →
    run x (length*(3*(Nine.fixed.period/3+k)+r)) 4=voice x k

variable {w : List Token} {x : Row}

theorem plain {g : Nat} (l : cutoff w≤g) : Nine.fixed.startBit w g=false := by
  apply Bool.eq_false_iff.mpr
  intro b
  have a := ((Nine.fixed.seedBit_iff _ _).mp b).bounds
  unfold cutoff delay at l
  omega

theorem bit (m : Initial w) (e : Fits x cards (menu w)) (h : Returns w x) (g : Nat) :
    (menu w g).getD (sample x g)=(Nine.fixed.startBit w g || Nine.fixed.laterBit (voice x) g) := by
  rw [menu,Nine.Code.laterBit]
  by_cases a : g<cutoff w
  · rw [if_pos a]
    split
    · rw [Bool.or_false];rfl
    rw [initialLow e (by unfold cutoff at a;omega),Bool.or_false]
    rfl
  have b := Nat.le_of_not_gt a
  have f : ¬g<Nine.fixed.period/3 := by unfold cutoff at a;omega
  rw [if_neg a,if_neg f,plain b,Bool.false_or,echo]
  have r : listen g=listen (g-Nine.fixed.period/3) := by
    have t := shift (g-Nine.fixed.period/3)
    rwa [Nat.sub_add_cancel (by omega)] at t
  rw [r]
  split
  · rename_i u
    have v := h _ (by unfold cutoff at a;omega) u
    rw [Nat.add_sub_of_le (by omega)] at v
    have q := Nine.fixed.pos
    have t := Nine.fixed.aligned
    rw [sample,if_neg (by omega)]
    exact v
  rename_i u
  symm
  exact Bool.eq_false_iff.mpr (fun v => u (destination m e v).2)

theorem equivalent (m : Initial w) (e : Fits x cards (menu w)) : Returns w x ↔ Copies w x := by
  constructor
  · intro h k l r u
    rw [e.data,show (3*(Nine.fixed.period/3+k)+r)/3=Nine.fixed.period/3+k by omega,bit m e h,
      plain (by unfold cutoff;omega),Bool.false_or,Nine.Code.laterBit,if_neg (by omega),
      Nat.add_sub_cancel_left]
  intro h k l u
  have b := h k l 0 (by decide)
  have a := Nine.fixed.pos
  have z := Nine.fixed.aligned
  rw [e.data,show (3*(Nine.fixed.period/3+k)+0)/3=Nine.fixed.period/3+k by omega,menu,
    if_neg (by unfold cutoff;omega),echo,Nat.add_comm _ k,shift,u,if_pos rfl,sample,
    if_neg (by omega),Nat.add_comm k] at b
  exact b

theorem line (m : Initial w) (e : Fits x cards (menu w)) (h : Returns w x) :
    Nine.fixed.Line w (receive cards (menu w) x) (voice x) := by
  let u := fun g => (menu w g).getD (sample x g)
  have q : Nine.fixed.Single w u (voice x) := fun g _ => bit m e h g
  have a : receive cards (menu w) x=Nine.fixed.filter (fun j => u (j/3)) := by
    funext j
    rw [receive,wire,current]
    rfl
  have b := active e
  rw [a] at b ⊢
  exact q.line b

variable (p : Two.CM.Table) (σ : Two.CM.State)

theorem reduction (h : Returns (encode p σ) (board (encode p σ))) :
    let w := encode p σ
    let x := board w
    Copies w x ∧
    (∀t,sparse (run x) t ↔ plate.fires (run x t)) ∧
    (plate.eventually x ↔ Two.CM.Terminates p σ) ∧
    ((∀n,∃t,n≤t ∧ sparse (run x) t) ↔ Two.CM.Terminates p σ) := by
  let w := encode p σ
  let u := Nine.Repeat.unit (Triad.instanceFor p σ)
  have a : Initial w := Literal.initial p σ
  have e := loaded w
  have o : (flow u (menu w) (board w)).Ordered :=
    fun k => ⟨_,(line a e h).fifo (active e) k⟩
  exact ⟨(equivalent a e).mp h,fun t => (e.every t).1,
    (alarm u _ e o).trans (Triad.universal p σ),(repeated u _ e o).trans (Triad.universal p σ)⟩

end Rule30.Penta.Toll.Swift.Hold.Boot
