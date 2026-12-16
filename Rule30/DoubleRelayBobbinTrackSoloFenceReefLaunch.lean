import Rule30.DoubleRelayBobbinTrackSoloFenceReefFlight
import Rule30.Locality

/-! A second one-cell aperture at the preceding site, with the same fixed observer and exactly five ticks of advance. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

variable {x : Row} {n : Nat}

/-- A high one site before the usual aperture leads the normal
release by five ticks. There is still no eastern guard. -/
structure Lead (x : Row) (n : Nat) : Prop where
  left : ∀i<(15:Int)*↑n-1,x i=stock i
  high : x (15*↑n-1)=true

theorem Lead.send (h : Lead x n) : Front (run x 1) (15*↑n-3) true := by
  let d : Int := 15*↑n
  have w : ∀i<d-1,x i=stock i := h.left
  have z : x (d-1)=true := h.high
  change Front (run x 1) (d-3) true
  constructor
  · intro i g
    rw [light_cone (y:=stock) (fun j _ l => w j (by omega)),evolution]
    unfold d
    exact cycle (by omega)
  have low : x (d-2)=false := by
    rw [w _ (by omega),cycle (i:=d-2) (j:= -2) (by unfold d;omega)]
    decide
  have high : x (d-3)=true := by
    rw [w _ (by omega),cycle (i:=d-3) (j:= -3) (by unfold d;omega)]
    decide
  refine ⟨?_,?_,?_⟩
  · rw [light_cone (y:=stock) (fun j _ l => w j (by omega)),evolution,
      cycle (j:=0) (by unfold d;omega)]
    decide
  · rw [show d-3+1=d-2 by omega,run,run,step,show d-2-1=d-3 by omega,
      show d-2+1=d-1 by omega,low,z,high]
    rfl
  rw [show d-3+2=d-1 by omega,run,run,step,show d-1-1=d-2 by omega,low,z]
  simp [localRule]

theorem Lead.cruise (h : Lead x n) (hn : 0<n) {t : Nat} (l : t≤30*n-5) :
    run x t 0=tone t := by
  cases t with
  | zero => exact h.left 0 (by omega)
  | succ t =>
    have a := h.send
    have u : 3*↑(5*n-2+1)=(15:Int)*↑n-3 := by omega
    rw [←u] at a
    rw [Nat.add_comm,run_add,approach _ a (by omega) (by omega),←lit]
    exact cycle (by omega)

theorem Lead.first (h : Lead x n) (hn : 0<n) : First x (30*n-5) := by
  constructor
  · have a := h.send
    have u : 3*↑(5*n-2+1)=(15:Int)*↑n-3 := by omega
    rw [←u] at a
    rw [show 30*n-5=1+6*(5*n-2+1) by omega]
    have e := next (lands _ a)
    rw [←run_add] at e
    exact e
  intro j l g
  apply quiet j
  rw [bell,idle,idle,←h.cruise hn (by omega : j≤30*n-5),
    ←h.cruise hn (by omega : j+1≤30*n-5)]
  exact g

theorem attach {t r : Nat} (w : ∀i≤(t:Int),x i=stock i)
    (h : First (run x t) r) : First x (t+r) := by
  constructor
  · rw [bell,Nat.add_assoc,run_add,run_add]
    exact h.1
  intro j l a
  by_cases k : j<t
  · have u (d : Nat) (y : d≤t) : run x d 0=run stock d 0 :=
      light_cone (fun i _ q => w i (by omega))
    rw [bell,u j (by omega),u (j+1) (by omega)] at a
    exact quiet j a
  apply h.2 (j-t) (by omega)
  rw [bell,←run_add,←run_add,←Nat.add_assoc,Nat.add_sub_of_le (by omega)]
  exact a

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
