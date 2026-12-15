import Rule30.ForwardLoomBalanceBoard

/-! A low score crosses early. Exactly the threshold arrives on
time and cancels the return. A larger score leaves the edge high,
producing a unique late report. -/
namespace Rule30.ForwardLoom.Balance
open HiddenTile Weave
open Ruler (frame)
open Scale (wire stop pin detector)
open Escort (clockPair)

theorem sync (w : Script) (k t : Nat) :
    (17+offset (wire w k)+stop w k+612+t)%34=(2+t)%34 := by
  obtain ⟨_,a,b⟩ := Scale.layout w k
  omega

theorem high (w : Script) (k : Nat) :
    (clockPair w k (stop w k+612)).testBit 0=true := by
  have v := sync w k 0
  rw [clockPair,pair,show (17+offset (wire w k)+(stop w k+612))%34=2 by omega]
  decide

variable {x : Row} {w : Script} {k : Nat} {s : Bool}

namespace Setup

theorem passed (h : Setup x w k) (e : x (pin w)=s) (g : k≤score w s) :
    Open (run x (stop w k+612)) := by
  have f := Scale.geometry w k
  have l := Scale.bound _ _ _ g
  have b : Open (run x (0+(stop w k+612))) := by
    apply Restart.realized (c:=clockPair w k)
    · intro i hi
      exact h.2 i (by omega)
    intro t ht
    rw [show (612:Int)-↑(stop w k+612)-↑(0:Nat)=Scale.start w-↑(width (wire w k)) by omega,
      Nat.zero_add]
    exact h.1.idle e (by omega)
  rwa [Nat.zero_add] at b

theorem waiting (h : Setup x w k) (e : x (pin w)=s) (g : k≤score w s) :
    Wait x (stop w k) := by
  have f := Scale.geometry w k
  have l := Scale.bound _ _ _ g
  have u : 23≤stop w k := by unfold Scale.stop;omega
  intro d hd
  have b := sync w k 0
  rw [←f,roof,pair,show (648-(d+1))%34=
    (17+offset (wire w k)+(stop w k+612-(d+1)))%34 by omega]
  exact h.1.idle e (by omega)

theorem quiet (h : Setup x w k) (e : x (pin w)=s) (g : k≤score w s)
    {t : Nat} (u : t<stop w k+612) : ¬detector.fires (run x t) := by
  by_cases r : stop w k≤t+23
  · exact before (by unfold Scale.stop;omega) (h.waiting e g) (h.passed e g) r u
  intro a
  have f := Scale.geometry w k
  have l := Scale.bound _ _ _ g
  have q := Scale.origin w
  have z : Strip (frame x t) (-↑t-64) 65 Scale.mark := by
    rw [show -↑t-64= -64-↑t by omega]
    exact (Scale.fires x t).mp a
  exact Scale.approach_pin h.1 e (q:=-↑t) (t:=t) (by omega) (by omega)
    (by omega) (Scale.last z)

theorem edge (h : Setup x w k) (e : x (pin w)=s) (g : k≤score w s) :
    run x (stop w k+612) 612=true ↔ k<score w s := by
  have f := Scale.geometry w k
  have l : duration (wire w k) s=1697+Weave.base (Scale.expand w)+918*score w s+1095*(3*k) :=
    (Scale.timing w (3*k) s).2
  have a := h.1.first e
  have b : frame x (stop w k+612) (Scale.start w-↑(width (wire w k)))=
      run x (stop w k+612) 612 := by
    rw [frame,f,show -↑(stop w k)+↑(stop w k+612:Nat)=(612:Int) by omega]
  rw [←b]
  by_cases z : k=score w s
  · rw [show stop w k+612=duration (wire w k) s by unfold Scale.stop;omega,a.2.1]
    simp [z]
  rw [a.1 _ (by unfold Scale.stop;omega),show pair (17+offset (wire w k)+(stop w k+612))=
    clockPair w k (stop w k+612) from rfl,high]
  exact iff_of_true rfl (by omega)

theorem late (h : Setup x w k) (e : x (pin w)=s) (g : k≤score w s) (t : Nat) :
    detector.fires (run x t) ↔ t=stop w k+1224 ∧ k<score w s := by
  by_cases u : t<stop w k+612
  · simp [h.quiet e g u,show t≠stop w k+1224 by omega]
  have z := (h.passed e g).exact (t-(stop w k+612))
  rw [←run_add,Nat.add_sub_of_le (by omega : stop w k+612≤t),h.edge e g] at z
  rw [z]
  omega

theorem outcome (h : Setup x w k) (e : x (pin w)=s) :
    detector.eventually x ↔ score w s≠k := by
  constructor
  · rintro ⟨t,f⟩ g
    have := ((h.late e (by omega) t).mp f).2
    omega
  intro z
  by_cases g : k≤score w s
  · exact ⟨_,(h.late e g _).mpr ⟨rfl,by omega⟩⟩
  exact ⟨_,Scale.positive h.1 e (by omega)⟩

end Setup

theorem result (x : Row) (w : Script) (k : Nat) :
    detector.eventually (board x w k) ↔ score w (x (pin w))≠k :=
  (ready ..).outcome (above _ _ _ (Int.le_refl _))

end Rule30.ForwardLoom.Balance
