import Rule30.DoubleRelayBobbinTrackSoloFenceReefDoor

/-! Two consecutive highs at the input site are an all-tick first report. At site zero the corresponding report uses two consecutive lows one tick later. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Door
variable {x : Row} {d y : Int} {q : Bool}

def flash (x : Row) (y : Int) (t : Nat) :=
  run x t (y+2)=true ∧ run x (t+1) (y+2)=true

def heard (x : Row) (y : Int) (t : Nat) :=
  flash x y t ∧ ∀j<t,¬flash x y j

theorem stockQuiet (j : Int) : ¬(stock j=true ∧ stock (j+3)=true)
    ∨ j%3≠2 := by
  let i : Fin 15 := ⟨(j%15).toNat,by omega⟩
  have a : (i.val:Int)=j%15 := by change (↑(j%15).toNat:Int)=_;omega
  have z : ∀k : Fin 15,¬(stock ↑k.val=true ∧ stock (↑k.val+3)=true)
      ∨ (k.val:Int)%3≠2 := by decide +kernel
  rw [cycle (i:=j) (j:=↑i.val) (by omega),cycle (i:=j+3) (j:=↑i.val+3) (by omega),
      show j%3=(i.val:Int)%3 by omega]
  exact z i

theorem At.approach (h : At x d q) (g : y+6≤d) {t : Nat} (l : t≤6) :
    run x t (y+2)=stock (y+2-d-3+3*↑t) := by
  by_cases e : t=6
  · subst t
    rw [h.step.west _ (by omega)]
    exact cycle (by omega)
  exact h.far (by omega)

theorem At.guard (h : At x d q) (g : d=y+3) {t : Nat} (l : t<6) :
    ¬flash x y t := by
  have m : y+2=d-1 := by omega
  intro u
  rw [flash,m,h.profile l] at u
  by_cases a : t+1<6
  · rw [h.profile a] at u
    exact (show ∀(b : Bool)(j : Fin 5),
        ¬(Door.profile b j.val=true ∧ Door.profile b (j.val+1)=true) by decide +kernel)
      q ⟨t,by omega⟩ u
  rw [show t=5 by omega,show 5+1=6 by rfl,h.contacts.2.2.2] at u
  exact (show ∀b,¬(Door.profile b 5=true ∧ b=true) by decide +kernel) q u

theorem At.early (h : At x d q) {k t : Nat} (g : d=y+3*k) (l : t<6*k) :
    ¬flash x y t := by
  let j := t/6
  let u := t%6
  have v : t=6*j+u := by unfold j u;omega
  have r : u<6 := by unfold u;omega
  have a := h.relay j
  rw [v,flash,run_add,show 6*j+u+1=6*j+(u+1) by omega,run_add]
  by_cases b : j+1=k
  · exact a.guard (by omega) r
  have m : y+6≤d-3*↑j := by unfold j at *;omega
  rw [a.approach m (t:=u) (by omega),a.approach m (t:=u+1) (by omega),
      show y+2-(d-3*↑j)-3+3*↑(u+1)=y+2-(d-3*↑j)-3+3*↑u+3 by omega]
  exact (stockQuiet _).resolve_right (by omega)

theorem At.endPoint (h : At x d q) {k : Nat} (g : d=y+3*k) :
    At (run x (6*k)) y q := by
  have a := h.relay k
  rw [show d-3*↑k=y by omega] at a
  exact a

theorem At.listen (h : At x d q) {k : Nat} (g : d=y+3*k) :
    flash x y (6*k) ↔ q=true := by
  have a := h.endPoint g
  rw [flash,a.live,run_add]
  exact ⟨And.left,fun e => ⟨e,by subst q;exact a.double⟩⟩

theorem At.hear (h : At x d true) {k : Nat} (g : d=y+3*k) :
    heard x y (6*k) :=
  ⟨(h.listen g).mpr rfl,fun _ l => h.early g l⟩

theorem At.station (h : At x d q) {n : Nat} (g : d=15*↑n) :
    (∀t<30*n+1,¬bell x t) ∧ (bell x (30*n+1) ↔ q=true) := by
  have a : Port x n := fun i e => (h.west _ (by omega)).trans (cycle (by omega))
  by_cases z : 0<n
  · have m := a.readout z
    rwa [show 1+30*n=30*n+1 by omega,←g,h.live] at m
  have e : n=0 := by omega
  subst n
  have k : d=0 := by omega
  rw [k] at h
  refine ⟨fun t l => ?_,?_⟩
  · rw [show t=0 by omega]
    exact a.armed
  change (run x 1 0=false ∧ run x 2 0=false) ↔ q=true
  rw [h.pair.1,h.pair.2]
  simp

end Door

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
