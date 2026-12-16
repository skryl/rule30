import Rule30.TrackBeaconMiddle

/-! Ten fixed spatial placements of one thirteen-bit mark.
The test runs every tick. All negative inputs see only idle
carrier at the window before the alternating stripe takes over. -/
namespace Rule30.TrackBeacon.Line
open HiddenTile Pace
open Ruler (frame)
set_option Elab.async false

def View (x : Row) (n k t : Nat) :=
  ∀ i : Int,port n k≤i → i+↑t≤11 → frame x t i=lane false t (i-port n k-2)

variable {w : Bits} {k t n : Nat} {x : Row}

theorem first (k : Nat) (l : t<start w) :
    View (raw k w) w.length k t := by
  intro i a b
  have c := untouched (idle k w t l) i (by unfold edge;omega) (by have := room w.length k;omega)
  exact c.trans (along _ _ _ _ rfl (by unfold edge;omega))

theorem rest (h : k≤w.count true) (g : start w≤t) (l : t<cutoff w.length k) :
    View (raw k w) w.length k t := by
  intro i a b
  have d := g
  unfold start at d
  have z := approaching (pulse k w) (t:=t-start w)
    (by unfold cutoff at l;unfold start;omega) i (by unfold edge;omega)
    (by unfold edge port cutoff start;omega)
  rw [←Ruler.add,Nat.add_sub_of_le g] at z
  exact z.trans (along _ _ _ _ (by unfold start at *;omega) (by unfold edge;omega))

theorem waiting (h : k≤w.count true) (l : t<cutoff w.length k) :
    View (raw k w) w.length k t := by
  by_cases a : t<start w
  · exact first k a
  exact rest h (by omega) l

set_option maxHeartbeats 2000000 in
theorem outside : ∀ t : Fin 17,∀ r : Fin 26,
    ¬∀ i : Fin 13,lane false t.val (↑r.val+↑i.val)=mark.testBit i.val := by decide +kernel

theorem ending : ∀u : Fin 10,0<u.val → ∀ d : Fin 10,
    ¬∀ i : Fin 13,10≤u.val+d.val+i.val →
      lane false (20-u.val) (↑u.val+↑d.val+↑i.val-12)=mark.testBit i.val := by decide +kernel

theorem quiet (h : View x n k t) (l : t<cutoff n k) : ¬fires (run x t) := by
  rintro ⟨z,a,b,f⟩
  have g (i : Fin 13) (e : port n k≤z+↑i.val-↑t) :
      lane false t (z+↑i.val-↑t-port n k-2)=mark.testBit i.val := by
    have d := i.isLt
    rw [←h _ e (by omega),frame,Int.sub_add_cancel]
    exact f i.val d
  by_cases clear : t+10≤cutoff n k
  · let p := z-↑t-port n k-2
    apply outside ⟨t%17,by omega⟩ ⟨(p%26).toNat,by omega⟩
    intro i
    exact (along _ _ _ _ (by dsimp;omega) (by dsimp [p];omega)).trans
      (g i (by unfold port;omega))
  let u := cutoff n k-t
  apply ending ⟨u,by unfold u;omega⟩ (by dsimp [u];omega) ⟨(z+10).toNat,by omega⟩
  intro i e
  dsimp only [u] at e ⊢
  refine (along _ _ _ _ ?_ ?_).trans (g i (by unfold port;omega))
  · unfold cutoff at *;omega
  unfold port;omega

theorem protect (h : View x n k t) (l : t<cutoff n k) :
    Gate.Cold (frame x t) (port n k) t := by
  rw [Gate.Cold,h _ (by omega) (by unfold port;omega),h _ (by omega) (by unfold port;omega),
    show port n k-port n k-2= -2 by omega,show port n k+1-port n k-2= -1 by omega]
  exact ⟨rfl,rfl⟩

end Rule30.TrackBeacon.Line
