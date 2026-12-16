import Rule30.DoubleRelayBobbinTrackSoloFenceReefDuoEffect

/-! Isolation from all other reports and full-history correctness on the edited packet. A changed live length signal can delete a real second digit without a phantom opening. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Duo
variable {x z : Row} {s a : Int} {n i j t w : Nat} {b q r : Bool}

/-- One touched cell, at the named date. -/
def edited (x : Row) (w : Nat) (s : Int) (b : Bool) (a : Int) (t : Nat) :=
  if t<w then run x t a else run (store (run x w) s b) (t-w) a

theorem far (h : s<a-↑(t-w) ∨ a+↑(t-w)<s) :
    edited x w s b a t=run x t a := by
  rw [edited]
  split
  · rfl
  have m : run x t=run (run x w) (t-w) := by rw [←run_add,Nat.add_sub_of_le (by omega)]
  rw [m]
  apply light_cone
  intro u l v
  rw [store,if_neg (by omega)]

/-- Both choices of generated site are isolated from all other
columns until those columns have finished either output. -/
theorem others (e : i<n) (f : j<n) (u : i≠j)
    (a : anchor n i-5≤s) (k : s≤anchor n i-3)
    (l : t≤arrival n j+22) (x : Row) (w : Nat) (b : Bool) :
    edited x w s b (detector n j) t=run x t (detector n j) := by
  apply far
  unfold detector anchor at *
  unfold arrival opening at l
  rcases Nat.lt_or_gt_of_ne u with h|h
  · have m := sep n h
    unfold pitch at m
    omega
  have m := sep n h
  unfold pitch at m
  omega

theorem earlierSignals (e : i<n) (a : anchor n i-5≤s) (k : s≤anchor n i-3)
    (l : t≤opening i+36) (m : opening i+24≤w) :
    edited x w s b (detector n i) t=run x t (detector n i) := by
  apply far
  unfold detector
  omega

def Valid (c : Nat → Bool) (t : Nat) (q b : Bool) :=
  c (t-1)=false ∧ c t=false ∧ (∀j,j+1<t → ¬(c j=false ∧ c (j+1)=false)) ∧
    c (t+20)=q ∧ c (t+22)=(q && b)

theorem connect (p : Data) (e : i<n) {c : Nat → Bool}
    (g : ∀j≤opening i+36,c j=run (board p n) j (detector n i))
    (k : ∀j,c (opening i+36+j)=run z j (detector n i))
    (h : Result z (detector n i) (flight n) q b) :
    Valid c (arrival n i) q b := by
  have eq := remaining e
  have t : 0<flight n := h.1.positive
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [show arrival n i-1=opening i+36+(flight n-1) by omega,k]
    exact h.1.previous
  · rw [←eq,k];exact h.1.now
  · intro j l
    by_cases a : j<opening i+36
    · rw [g _ (by omega),g _ (by omega)]
      exact (starts p e).earlier j l
    have y := h.1.earlier (j-(opening i+36)) (by omega)
    rw [←k,←k,show opening i+36+(j-(opening i+36))=j by omega,
      show opening i+36+(j-(opening i+36)+1)=j+1 by omega] at y
    exact y
  · rw [←eq,Nat.add_assoc,k];exact h.2.1
  rw [←eq,Nat.add_assoc,k];exact h.2.2

theorem delete (p : Data) (e : i<n) (a : (p i).1=true) :
    Valid (edited (board p n) (opening i+24) (anchor n i-3) false (detector n i))
      (arrival n i) false (p i).2 := by
  apply connect p e _ _ (lengthControl p e a).2
  · exact fun j l => earlierSignals e (by omega) (by omega) l (by omega)
  intro j
  rw [edited,if_neg (by omega),lengthCut,←run_add,
      show opening i+36+j-(opening i+24)=12+j by omega]

theorem substitute (p : Data) (e : i<n) (a : (p i).1=true) (b : Bool) :
    Valid (edited (board p n) (opening i+36) (anchor n i-5) b (detector n i))
      (arrival n i) true b := by
  apply connect p e _ _ (dataControl p e a b)
  · exact fun j l => earlierSignals e (by omega) (by omega) l (by omega)
  intro j
  rw [edited,if_neg (by omega),dataCut,show opening i+36+j-(opening i+36)=j by omega]

end Duo

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
