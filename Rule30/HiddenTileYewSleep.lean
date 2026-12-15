import Rule30.HiddenTileYewChannel

/-! A dormant finite western packet with period supplied by
the phase of the untouched upper stock. -/
namespace Rule30.HiddenTile.Yew
open Rotor.Front.Pair.Compass (stock bit)
open Ruler

variable {x : Row} {j : Int} {t w n : Nat} {b : Bool}

def idle (x : Row) (j : Int) : Row := fun i => if i<j then x i else stock 63 i

theorem idle.high (x : Row) (j : Int) (u : Nat) (i : Int) (l : j≤i) :
    frame (idle x j) u i=stock (63+u) i := by
  have q : ∀k≥j,idle x j k=stock 63 k := fun _ p => if_neg (by omega)
  exact (same q u i l).trans (congrFun (Rotor.Front.Pair.Compass.DoubleTape.phase _ _) i)

theorem Clasp.low (h : Clasp x j b 63 t) (l : w≤t) :
    ∀i<j, frame x w i=frame (idle x j) w i := by
  induction w with
  | zero =>
    intro i e
    rw [origin,origin,idle,if_pos e]
  | succ w ih =>
    intro i e
    have g (v : Int) (lo : v<j+2) : frame x w v=frame (idle x j) w v := by
      by_cases a : v<j
      · exact ih (by omega) v a
      have z := h.1 w (by omega) ⟨(v-j).toNat,by omega⟩
      dsimp only at z
      rw [show j+↑(v-j).toNat=v by omega] at z
      exact z.trans (idle.high x j w v (by omega)).symm
    rw [add,add,Rotor.tick,Rotor.tick,g _ (by omega),g _ (by omega),g _ (by omega)]

private theorem twice (h : ∀i≥j,frame x t i=x i) :
    ∀i≥j-1,frame x (t+t) i=x i := by
  intro i l
  rw [add]
  by_cases p : frame x t i=x i
  · have q : ∀k≥i,frame x t k=x k := by
      intro k hk
      by_cases f : k=i
      · rwa [f]
      exact h _ (by omega)
    exact (same q t i (by omega)).trans p
  have f : Rightmost (frame x t) x i := ⟨p,fun _ _ => h _ (by omega)⟩
  exact (by decide : ∀a b c : Bool,a≠b → b≠c → a=c) _ _ _ (front f t).1 p

theorem idle.period (x : Row) (j : Int) (w : Nat) :
    ∀i≥j-↑w,frame (idle x j) (101*2^w) i=idle x j i := by
  induction w with
  | zero =>
    intro i l
    rw [high _ _ _ _ (by omega),idle,if_neg (by omega),stock,stock]
    exact bit.same (by simp;omega)
  | succ w ih =>
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_two,show j-↑(w+1:Nat)=j-↑w-1 by omega]
    exact twice ih

theorem idle.loop (x : Row) (j : Int) (l : 2^w ∣ n+3) (u : Nat) :
    ∀i≥j-↑w,frame (idle x j) (u+101*(n+3)) i=frame (idle x j) u i := by
  obtain ⟨m,e⟩ := l
  rw [e,←Nat.mul_assoc,Nat.add_comm]
  clear e
  induction m with
  | zero => simp
  | succ m ih =>
    intro i a
    rw [Nat.mul_succ,Nat.add_comm (101*2^w*m),Nat.add_assoc,add]
    exact (same (period x j w) _ i a).trans (ih i a)

theorem Clasp.awake (h : Clasp x (ray n) b 63 (delay n b)) (l : 2^w ∣ n+3)
    (i : Int) (e : ray n-↑w≤i) (q : i<ray n) :
    frame x (delay n b) i=frame x (delay n true) i := by
  cases b
  · rw [h.low (Nat.le_refl _) _ q,h.low (w:=delay n true) (by simp [delay];omega) _ q,
      show delay n false=delay n true+101*(n+3) by simp [delay];omega]
    exact idle.loop x _ l _ _ e
  rfl

end Rule30.HiddenTile.Yew
