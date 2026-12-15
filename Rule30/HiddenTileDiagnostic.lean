import Rule30.HiddenTileIntervention

/-!
Raising the generated command bit enables the final gate on every
input. The same fixed detector in the diagnostic run then reports
exactly when the third label is zero. The lower timing patch and all
other sites at the intervention time are kept.
-/
namespace Rule30.HiddenTile.Watch
open Ruler (frame)
open Phase (transit)
open Cascade (last lastWidth)

theorem interface : ∀ t : Fin 9, 2≤lastWidth t.val ∧ ∀ p∈last true t.val,
    p.testBit 0=lane false (23+t.val) (-2) ∧
    (p.testBit 0 || p.testBit 1)=
      (lane false (23+t.val) (-2) || lane false (23+t.val) (-1)) := by
  decide +kernel

theorem frozen (n : Nat) (a b : Bool) (t : Nat) (ht : t<9) :
    Gate.Cold (frame (force n a b false) t) 17 (23+t) := by
  obtain ⟨p,hp,w⟩ := atForce n a b false
  have ok : Cascade.Safe (last true) lastWidth t := by
    intro i
    exact Cascade.checkLast true ⟨i.val,by omega⟩
  obtain ⟨q,hq,u⟩ := Cascade.arrive ok hp w
  obtain ⟨l,g⟩ := interface ⟨t,ht⟩
  change 2≤lastWidth t at l
  have f : frame (force n a b false) t 17=q.testBit 0 := by
    have e := u 0 (by omega)
    simpa only [Int.natCast_zero,Int.add_zero] using e
  have r : frame (force n a b false) t (17+1)=q.testBit 1 := by
    have e := u 1 (by omega)
    rw [show (17:Int)+↑t+↑(1:Nat)=17+1+↑t by omega] at e
    exact e
  rw [Gate.Cold,f,r];exact g q hq

theorem line (n : Nat) (a b : Bool) (t : Nat) (ht : t≤9) (i : Int)
    (lo : -9≤i) (hi : i<17) :
    frame (force n a b false) t i=lane false (23+t) (i-19) := by
  induction t generalizing i with
  | zero =>
    have l := layout n
    rw [Ruler.origin,force,Cascade.set,if_neg (by omega),
      sample _ _ _ _ _ _ (by omega)]
    have g := idle n a b false (transit n+23) (i-30-↑(transit n+23)) (by omega)
    rw [frame,Int.sub_add_cancel,braid,Cascade.labels,if_neg (by omega)] at g
    rw [g,show (if (i-30-↑(transit n+23)-Phase.port n)/26= -2 then false else false)=false
      by simp,lane,lane,clock,clock,show (transit n+23)%17=(23+0)%17 by
      unfold Phase.transit;omega,
      show (i-30-↑(transit n+23)-Phase.port n)%26=(i-19)%26 by omega]
  | succ t ih =>
    have h := frozen n a b t ht
    have g (k : Int) (l : -9≤k) (r : k≤17) :
        frame (force n a b false) t k=lane false (23+t) (k-19) := by
      by_cases z : k=17
      · subst k;exact h.1
      exact ih (by omega) k l (by omega)
    have w : (frame (force n a b false) t (i+1) || frame (force n a b false) t (i+2))=
        (lane false (23+t) (i-19+1) || lane false (23+t) (i-19+2)) := by
      by_cases z : i=16
      · subst i;exact h.2
      rw [g _ (by omega) (by omega),g _ (by omega) (by omega),
        show i+1-19=i-19+1 by omega,show i+2-19=i-19+2 by omega]
    rw [advance,←Nat.add_assoc,lane_next,localRule,localRule,g _ lo (by omega),w]

theorem enable (n : Nat) (a b c : Bool) (t : Nat) :
    detector.fires (run (force n a b c) t) ↔ t=9 ∧ c=false := by
  have m := unchanged n a b c (transit n+23) 9 (by have := layout n;omega)
    (force n a b c) (by intro i hi;rw [force,Cascade.set,if_neg (by omega)])
  have output : ∀ e, run (force n a b e) 9 26=(!e) := by
    intro e
    obtain ⟨p,hp,w⟩ := atForce n a b e
    exact release hp w
  rw [fires]
  constructor
  · intro h
    have e := (m t).mp (by
      intro i lo hi
      rw [h i lo (by omega),bit,if_pos (.inl hi)])
    subst t
    have g := h 26 (by decide) (by decide)
    rw [bit,if_pos (.inr rfl),output] at g
    exact ⟨rfl,by simpa using g⟩
  rintro ⟨rfl,rfl⟩ i lo hi
  rw [bit]
  by_cases l : i<0
  · rw [if_pos (.inl l)]
    exact (m 9).mpr rfl i lo l
  by_cases u : i=26
  · rw [if_pos (.inr u),u,output];rfl
  rw [if_neg (by omega)]
  have z := line n a b 9 (by decide) (i-9) (by omega) (by omega)
  rw [frame,show i-9+↑(9:Nat)=i by omega,lane,show (i-9-19)%26=(i-2)%26 by omega] at z
  exact z

end Rule30.HiddenTile.Watch
