import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnPatch

/-!
Identical boundary histories yield the very same western patch for either debit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Boundary (x y : Row) (H : Int) (T : Nat) :=
  ∀t<T,Rule30.run x t (↑t+H)=Rule30.run y t (↑t+H) ∧
    Rule30.run x t (↑t+H+1)=Rule30.run y t (↑t+H+1)

variable {x y a b : Row} {H q : Int} {T : Nat}

theorem agree (h : ∀i≤q,a i=b i) (f : x q=y q) (g : x (q+1)=y (q+1))
    (i : Int) (l : i<q) : pull x q a i=pull y q b i := by
  have z : (fun k : Nat => a (q-↑k))=fun k : Nat => b (q-↑k) := by
    funext k
    exact h _ (by omega)
  unfold pull
  rw [z,f,g,if_neg (by omega),if_neg (by omega)]

theorem commonWest (h : Boundary x y H T) (g : ∀j<↑T+H,a j=b j) (i : Int) (l : i<H) :
    splice x H T a i=splice y H T b i := by
  induction T generalizing a b with
  | zero =>
    simp only [splice,if_neg (show ¬ H≤i by omega)]
    exact g _ (by omega)
  | succ T ih =>
    have v := h T (Nat.lt_succ_self _)
    rw [splice,splice]
    exact ih (fun j u => h j (by omega))
      (agree (fun j u => g j (by omega)) v.1 v.2)

theorem periphery {o d : Int} {t s : Nat}
    (h : Shared x y o d t (intercept o d s)) (l : s≤T) :
    Boundary x y (intercept o d T) T := by
  intro i g
  have v (j : Int) (a : j≤↑i+intercept o d T+1) :
      Rule30.run x i j=Rule30.run y i j := by
    by_cases u : i<t
    · exact westCone h.2 i j (by unfold intercept at *;omega)
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show t≤i by omega)
    have w := stays h.1 k (j-o+↑i) (by unfold intercept at *;omega)
    rw [←e,rail,rail,show o-↑i+(j-o+↑i)=j by omega] at w
    exact w
  exact ⟨v _ (by omega),v _ (by omega)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return
