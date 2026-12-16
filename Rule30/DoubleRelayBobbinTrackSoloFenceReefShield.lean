import Rule30.DoubleRelayBobbinTrackSoloFenceReefLaunch

/-! An inactive control can have any eastern suffix. A moving bound rules out an earlier report across every intervening sample. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

variable {x : Row} {d : Int}

/-- Preserve one extra eastern cell beyond the loose aperture. -/
def Clear (x : Row) (d : Int) := ∀i<d+2,x i=stock (i-d)

private def radius (t : Nat) : Int := 2-↑(t/3)

private theorem test : ∀t : Fin 6, radius (t.val+1)≤radius t.val ∧
    (radius (t.val+1)<radius t.val ∨ stock (radius t.val-1+3*↑t.val)=true) := by
  decide +kernel

private theorem shield (h : Clear x d) (t : Nat) (a : t≤6) :
    ∀i<d+radius t,run x t i=stock (i-d+3*↑t) := by
  induction t with
  | zero => simpa [run,Clear,radius] using h
  | succ t ih =>
    have k := ih (by omega)
    obtain ⟨f,g⟩ := test ⟨t,by omega⟩
    change radius (t+1)≤radius t at f
    change radius (t+1)<radius t ∨ stock (radius t-1+3*↑t)=true at g
    intro i l
    rw [run,step,k _ (by omega),k _ (by omega),
      show i-1-d+3*↑t=i-d+3*↑t-1 by omega,
      show i-d+3*↑(t+1)=i-d+3*↑t+3 by omega,←rule]
    by_cases b : i+1<d+radius t
    · rw [k _ b,show i+1-d+3*↑t=i-d+3*↑t+1 by omega]
    have s := g.resolve_left (by omega)
    rw [show i-d+3*↑t=radius t-1+3*↑t by omega,s]
    simp [localRule]

theorem Clear.move (h : Clear x d) : Clear (run x 6) (d-3) := by
  intro i a
  have q : radius 6=0 := rfl
  rw [shield h 6 (by omega) _ (by omega)]
  exact cycle (by omega)

theorem Clear.early (h : Clear x d) {t : Nat} (l : t≤6) (w : 0<d) :
    run x t 0=stock (-d+3*↑t) := by
  have n : 0≤radius t := by unfold radius;omega
  rw [shield h t l _ (by omega),Int.zero_sub]

theorem traverse (n : Nat) (h : Clear x (3*↑n)) {t : Nat} (l : t≤6*n+1) :
    run x t 0=stock (-(3*↑n)+3*↑t) := by
  induction n generalizing x t with
  | zero =>
    have r : 0<3*↑(0:Nat)+radius t := by unfold radius;omega
    rw [shield h t (by omega) _ (by omega),Int.zero_sub]
  | succ n ih =>
    by_cases b : t≤6
    · exact h.early b (by omega)
    have g := h.move
    rw [show (3:Int)*↑(n+1)-3=3*↑n by omega] at g
    have z := ih g (t:=t-6) (by omega)
    rw [←run_add,show 6+(t-6)=t by omega] at z
    rw [z]
    exact cycle (by omega)

theorem delay {n : Nat} (h : Clear x (15*↑n)) {t : Nat} (l : t≤30*n+1) :
    run x t 0=tone t := by
  rw [show (15:Int)*↑n=3*↑(5*n) by omega] at h
  rw [traverse _ h (by omega),←lit]
  exact cycle (by omega)

theorem mute {n : Nat} (h : Clear x (15*↑n)) {t : Nat} (l : t≤30*n) : ¬bell x t := by
  rw [bell,delay h (by omega : t≤30*n+1),delay h (by omega : t+1≤30*n+1)]
  simpa [bell,idle] using quiet t

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
