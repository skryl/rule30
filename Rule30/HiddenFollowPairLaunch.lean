import Rule30.HiddenFollowPairFlight

/-!
Every slot includes two more blank relay sections on the east.
They bound the light cone for the joint launch. In a dormant
slot the same sections simply lengthen the passage by 136 ticks.
-/
namespace Rule30.HiddenFollow.Pair
open HiddenTile
open Relay (block seam)
open Ruler (frame)

def pad := 2^78*block false+block false
def cell (a b : Bool) := 2^234*pad+pattern a b

theorem ordinary (b : Bool) : Pass 78 (block b) 68 := by
  have h : ∀b,Cycle 78 (block b) := by decide +kernel
  refine ⟨h b,?_⟩
  intro x j s q
  have go (t : Nat) (l : t≤68) : (Relay.table b t).On (frame x t) j := by
    induction t with
    | zero =>
      rw [Ruler.origin]
      obtain ⟨i,l,w⟩ := q
      have u := Pace.join (j:=j+↑(78:Nat)) (l:=78) (by rwa [Int.add_sub_cancel])
        w (h b).initial
      obtain ⟨a,c,d⟩ := Relay.align b ⟨i,l⟩
      dsimp only at a c d
      rw [Int.add_sub_cancel,Nat.add_comm 78,←c,←d] at u
      exact ⟨i,a,u⟩
    | succ t ih =>
      obtain ⟨i,z,r⟩ := ih (by omega)
      have v := List.all_eq_true.mp (Relay.verified b ⟨t,l⟩) _ (List.mem_range.mpr z)
      rw [Stage.test,Bool.and_eq_true] at v
      exact Stage.sound v.2 r
  refine ⟨?_,?_,by decide⟩
  · intro t l
    obtain ⟨i,z,r⟩ := go t (by omega)
    have v := List.all_eq_true.mp (Relay.verified b ⟨t,l⟩) _ (List.mem_range.mpr z)
    rw [Stage.test,Bool.and_eq_true,decide_eq_true_eq] at v
    exact r.trim v.1.1 v.1.2
  obtain ⟨i,z,r⟩ := go 68 (by decide)
  have end_eq : ∀b,∀i : Fin (Relay.table b 68).count,i.val<seam.count ∧
      (Relay.table b 68).width i.val=seam.width i.val ∧
      (Relay.table b 68).value i.val=seam.value i.val := by decide +kernel
  obtain ⟨a,c,d⟩ := end_eq b ⟨i,z⟩
  dsimp only at a c d
  rw [c,d] at r
  exact ⟨i,a,r⟩

theorem alternate : Pass 234 (pattern true false) 204 := by
  have e : pattern true false=2^78*(2^78*block false+block true)+block true := by decide +kernel
  rw [e]
  exact (ordinary true).both ((ordinary true).both (ordinary false) (by decide +kernel))
    (by decide +kernel)

theorem full {a b : Bool} (h : (a && b)=false) (g : Pass 234 (pattern a b) 204) : Pass 390 (cell a b) 340 := by
  have z : Pass 156 pad 136 := (ordinary false).both (ordinary false) (by decide +kernel)
  have r : ∀a b,(a && b)=false → Cycle 390 (cell a b) := by decide +kernel
  exact g.both z (r _ _ h)

def pulse : Nat → Nat
  | 0 => cell true true
  | t+1 => tick (pulse t)

theorem guards : ∀ t : Fin 153, pulse t.val%4=clock false t.val%4 := by decide +kernel
theorem charged : 34<seam.count ∧ seam.width 34≤390-2*153 ∧
    pulse 153%2^(seam.width 34)=seam.value 34 := by decide +kernel

theorem launch {x : Row} {j : Int} (h : Strip x j 390 (cell true true)) : Wave x j 153 := by
  have u (t : Nat) : Strip (frame x t) j (390-2*t) (pulse t) := by
    induction t with
    | zero => rw [Ruler.origin];exact h
    | succ t ih =>
      rw [show 390-2*(t+1)=390-2*t-2 by omega]
      exact ih.next
  exact ⟨fun t l => (u t).trim (by omega) (guards ⟨t,l⟩),
    ⟨34,charged.1,(u 153).trim charged.2.1 charged.2.2⟩,by decide⟩

end Rule30.HiddenFollow.Pair
