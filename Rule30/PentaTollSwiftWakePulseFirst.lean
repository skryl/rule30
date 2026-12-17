import Rule30.PentaTollSwiftWakePulseRun

/-!
For the two-literal seed the alarm's first occurrence has a
closed form. The logarithmic visit to the launch column begins
at residue one modulo five. The first eligible pulse follows on
the very next tick.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
open Carrier ZeroReturn.GrowingGate
set_option Elab.async false
set_option maxHeartbeats 3200000

def check (z : Row) (j : Int) := z (j-2)=true ∧ z (j-1)=false ∧ z j≠z (j-8)
def First (x : Row) (d t : Nat) := (∀ u,u<t → ¬visible x d u) ∧ visible x d t

theorem rule (x : Row) (d t : Nat) :
    visible x d t ↔ check (ray x t) (↑t.log2-↑d) := by
  simp only [visible,beat,check,shift,ray,path,
    show (↑t.log2:Int)-↑t-2-↑d=↑t.log2-↑d-2-↑t by omega,
    show (↑t.log2:Int)-↑t-1-↑d=↑t.log2-↑d-1-↑t by omega,
    show (↑t.log2:Int)-↑t-↑d=↑t.log2-↑d-↑t by omega,
    show (↑t.log2:Int)-↑t-8-↑d=↑t.log2-↑d-8-↑t by omega]

theorem silent {x : Row} {t : Nat} {j : Int} (g : Agree j (ray x t) (ray ether t)) :
    ¬check (ray x t) j := by
  intro h
  apply h.2.2
  rw [g _ (by omega),g _ (by omega)]
  exact spatial _ (by omega)

theorem earlySeed (a b : Bool) {d t : Nat} (l : t<20) (p : d%8=0) :
    ¬visible (patch a b) d t := by
  rw [rule]
  have r : t.log2<5 := by
    by_cases h : t=0
    · subst t;simp
    exact (Nat.log2_lt h).mpr (by omega)
  by_cases e : d=0
  · subst d
    have small : ∀ a b : Bool,∀ k : Fin 20,∀ i : Fin 5,
        (k.val=0 ∧ i.val=0 ∨ 2^i.val≤k.val ∧ k.val<2^(i.val+1)) →
        ¬check (sample (patch a b) k.val) (↑i.val-↑(0:Nat)) := by
      unfold check
      decide +kernel
    have u : t=0 ∧ t.log2=0 ∨ 2^t.log2≤t ∧ t<2^(t.log2+1) := by
      by_cases e : t=0
      · subst t;simp
      exact Or.inr ⟨Nat.log2_self_le e,Nat.lt_log2_self⟩
    have q := small a b ⟨t,l⟩ ⟨t.log2,r⟩ u
    have f : sample (patch a b) t=ray (patch a b) t := funext (sample_eq _ _)
    dsimp only at q
    rwa [f] at q
  exact silent (fun i v => (patchWest a b).after _ _ (by omega))

theorem sourceBeat {x : Row} {j s t : Nat} (g : Launch x j s) (l : s≤t) :
    check (ray x t) j ↔ t%5=2 ∨ t%5=4 := by
  have p := g.2.1
  have q : ray x t (↑j-1)=false := g.ready.1 _ l
  have u := g.different l 1 (by decide)
  rw [Nat.one_mul,show (↑(8:Nat):Int)=8 by decide] at u
  have tab : ∀ i : Fin 5,ray ether i.val 6=true ↔ i.val=2 ∨ i.val=4 := by decide +kernel
  rw [check,g.agree l _ (by omega),q,spatial t (i:=↑j-2) (j:=6) (by omega),phase]
  simpa [u] using tab ⟨t%5,by omega⟩

theorem period {n : Nat} (l : n%8=0) : 2^n%5=1 := by
  have p (k : Nat) : 2^(8*k)%5=1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]
  simpa [show 8*(n/8)=n by omega] using p (n/8)

theorem first {a b : Bool} {j s d : Nat} (g : Launch (patch a b) j s) (p : d%8=0)
    (v : 8≤j) (w : s≤20) : First (patch a b) d (2^(d+j)+1) := by
  let n := d+j
  have u := g.2.1
  have e := period (show n%8=0 by unfold n;omega)
  have z : 20≤2^n := Nat.le_trans (by decide : 20≤2^8)
    (Nat.pow_le_pow_right (by decide) (by unfold n;omega))
  have now (t : Nat) (l : 2^n≤t) (h : t≤2^n+1) :
      visible (patch a b) d t ↔ t%5=2 ∨ t%5=4 := by
    have r : t≠0 := by omega
    have ht := (Nat.le_log2 r).mpr l
    have hk : t.log2<n+1 := (Nat.log2_lt r).mpr (by rw [Nat.pow_succ];omega)
    rw [rule,show (↑t.log2:Int)-↑d=↑j by unfold n at *;omega,sourceBeat g (by omega)]
  change First _ _ (2^n+1)
  refine ⟨fun t h => ?_,(now _ (by omega) (by omega)).mpr (by omega)⟩
  by_cases a0 : 2^n≤t
  · rw [now t a0 (by omega)]
    omega
  by_cases r : t<20
  · exact earlySeed a b r p
  have h0 : t.log2<n := (Nat.log2_lt (show t≠0 by omega)).mpr (by omega)
  rw [rule]
  exact silent (fun i l => g.agree (by omega) i (by unfold n at *;omega))

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
