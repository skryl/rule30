import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorCarry

/-!
The first three stages of the tower are the literal command, units
and high register pins. Between units and high the diagnostic reset
therefore changes exactly one site.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor
open Arithmetic (Agree)
open TrackSpool.Quotient.Delay
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open Ruler (frame)
set_option maxHeartbeats 2100000
set_option maxRecDepth 4200

variable {a : Tower} {x : Row} {r : Reg} {j : Int} {k : Nat}

theorem Tower.On.low (h : a.On x j k) (z : Agree 18 a.seed r.bits)
    (m : Nat) (l : m≤k) : Strip (frame x (272*m)) (j-18) 18 (r.roll m).seed := by
  induction m with
  | zero =>
    rw [Nat.mul_zero,Ruler.origin]
    intro i b
    have g := (congrFun h.2 (17-i)).trans (z _ (by omega))
    rw [Time.west,Reg.bits,show 17-(17-i)=i by omega,
      show j-1-↑(17-i:Nat)=j-18+↑i by omega] at g
    exact g
  | succ m ih =>
    have w := h.wait m 1 l
    rw [Nat.mul_one] at w
    rw [Nat.mul_succ,Ruler.add]
    change Strip _ _ _ (r.roll m).next.seed
    rw [←(r.roll m).cycle]
    exact fly (ih (by omega)) (r.roll m).bound w

theorem Tower.On.bits (h : a.On x j k) (z : Agree 18 a.seed r.bits)
    (m : Nat) (l : m≤k) : Agree 18 (a.raw m) (r.roll m).bits := by
  intro i b
  have g := h.low z m l (17-i) (by omega)
  rw [←h.orbit _ l,Time.west,Reg.bits,show j-1-↑i=j-18+↑(17-i:Nat) by omega,g]

def digit (i : Nat) := if i=0 then 13 else if i=1 then 16 else 17

theorem Reg.switches (r : Reg) : ∀i : Fin 3, ∀u : Fin 18,u.val≤digit i.val →
    (r.roll (2^i.val)).bits u.val=(r.bits u.val ^^ decide (u.val=digit i.val)) := by
  rcases r with ⟨_|_,_|_,_|_⟩ <;> decide +kernel

theorem Tower.On.first (h : a.On x j k) (z : Agree 18 a.seed r.bits) (l : 4≤k)
    (i : Nat) (e : i<3) : a.tap i=digit i := by
  have d : digit i<18 := by unfold digit;split <;> first | omega | split <;> omega
  have w : 2^i≤k := by
    have u := (by decide : ∀i : Fin 3,2^i.val≤4) ⟨i,e⟩
    exact Nat.le_trans u l
  have g (n : Nat) (b : n≤digit i) :
      a.raw (2^i) n=(a.raw 0 n ^^ decide (n=digit i)) := by
    rw [h.bits z _ w n (by omega),h.bits z 0 (by omega) n (by omega)]
    exact r.switches ⟨i,e⟩ ⟨n,by omega⟩ b
  by_cases v : a.tap i<digit i
  · have s := a.flip 0 i
    rw [Nat.zero_add,g _ (by omega),decide_eq_false (by omega)] at s
    cases q : a.raw 0 (a.tap i) <;> simp [q] at s
  by_cases m : digit i<a.tap i
  · have u := a.prior 0 i (digit i) m
    rw [Nat.zero_add,g _ (by omega),decide_eq_true rfl] at u
    cases q : a.raw 0 (digit i) <;> simp [q] at u
  omega

theorem Tower.On.single (h : a.On x j k) (z : Agree 18 a.seed r.bits) (m : Nat) (l : m+4≤k) :
    let u := frame x (272*m)
    let v := frame x (272*(m+2))
    let w := frame x (272*(m+4))
    let p := j-17
    let q := j-18
    v p=(!u p) ∧ w q=(!u q) ∧ frame (put v p (!v p)) 544 q=u q := by
  have b : a.site j 1=j-17 := by
    rw [Tower.site,h.first z (by omega) 1 (by decide),show digit 1=16 by decide];omega
  have g : a.site j 2=j-18 := by
    rw [Tower.site,h.first z (by omega) 2 (by decide),show digit 2=17 by decide];omega
  obtain ⟨v,_,_,o,s⟩ := h.carry m 1 l
  rw [b] at v
  rw [g] at o s
  refine ⟨v,o,?_⟩
  have e : a.reset j 1 (frame x (272*m)) (frame x (272*(m+2)))=
      put (frame x (272*(m+2))) (j-17) (!frame x (272*(m+2)) (j-17)) := by
    funext i
    rw [Tower.reset,b,g,put]
    by_cases l : i=j-17
    · subst i
      rw [if_pos (by omega),if_pos rfl]
      rw [show 2^1=2 by decide] at v
      rw [v,Bool.not_not]
    rw [if_neg (by omega),if_neg l]
  rw [←e]
  exact s

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor
