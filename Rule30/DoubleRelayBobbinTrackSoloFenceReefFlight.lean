import Rule30.DoubleRelayBobbinTrackSoloFenceReef

/-! All intermediate samples agree with the period-five stock. A single set cell determines the exact first 00, even with an adversarial eastern tail. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

variable {x : Row} {b : Bool}

theorem approach (n : Nat) (h : Front x (3*↑(n+1)) b) {t : Nat} (l : t≤6*(n+1))
    {i : Int} (g : i≤0) : run x t i=stock (i-3*↑(n+1)+3*↑t) := by
  induction n generalizing x b t with
  | zero => exact h.before (by omega) (by omega)
  | succ n ih =>
    by_cases e : t≤6
    · exact h.before e (by omega)
    have a := h.move
    rw [show (3:Int)*↑(n+1+1)-3=3*↑(n+1) by omega] at a
    have d := ih a (t:=t-6) (by omega)
    rw [←run_add,show 6+(t-6)=t by omega] at d
    rw [d]
    exact cycle (by omega)

theorem lands (n : Nat) (h : Front x (3*↑(n+1)) b) :
    Front (run x (6*(n+1))) 0 true := by
  induction n generalizing x b with
  | zero => exact h.move
  | succ n ih =>
    have a := h.move
    rw [show (3:Int)*↑(n+1+1)-3=3*↑(n+1) by omega] at a
    rw [show 6*(n+1+1)=6+6*(n+1) by omega,run_add]
    exact ih a

def tone (t : Nat) := decide (t%5≠0)
def bell (x : Row) (t : Nat) := run x t 0=false ∧ run x (t+1) 0=false
def First (x : Row) (t : Nat) := bell x t ∧ ∀j<t,¬bell x j

theorem lit (t : Nat) : stock (3*↑t)=tone t := by
  let u : Fin 5 := ⟨t%5,by omega⟩
  have a : u.val=t%5 := rfl
  have e : ∀j : Fin 5, stock (3*↑j.val)=tone j.val := by decide +kernel
  rw [cycle (i:=3*↑t) (j:=3*↑u.val) (by omega),e]
  simp [tone,a]

theorem idle (t : Nat) : run stock t 0=tone t := by
  rw [evolution,Int.zero_add,lit]

theorem quiet (t : Nat) : ¬bell stock t := by
  simp [bell,idle,tone]
  omega

theorem cruise {n : Nat} (hn : 0<n) (h : Front x (15*↑n) b) {t : Nat} (l : t≤30*n) :
    run x t 0=tone t := by
  have a : 3*↑(5*n-1+1)=(15:Int)*↑n := by omega
  rw [←a] at h
  rw [approach _ h (by omega) (by omega),←lit]
  exact cycle (by omega)

theorem contact {n : Nat} (hn : 0<n) (h : Front x (15*↑n) b) :
    Front (run x (30*n)) 0 true := by
  have a : 3*↑(5*n-1+1)=(15:Int)*↑n := by omega
  rw [←a] at h
  rw [show 30*n=6*(5*n-1+1) by omega]
  exact lands _ h

theorem next (h : Front x 0 true) : bell x 0 := by
  have r : x (0-1)=false := h.west (0-1) (by decide)
  obtain ⟨a,c,_⟩ := h.cap
  exact ⟨a,by rw [run,run,step,r,a,c];rfl⟩

/-- Every time, including the join between successive six-tick
flights. The observer has no phase input or countdown. -/
theorem first {n : Nat} (hn : 0<n) (h : Front x (15*↑n) b) : First x (30*n) := by
  constructor
  · exact next (contact hn h)
  intro j e g
  exact quiet j (by rw [bell,idle,idle,←cruise hn h (by omega : j≤30*n),
    ←cruise hn h (by omega : j+1≤30*n)];exact g)

theorem loose {n : Nat} (hn : 0<n) (w : ∀i<(15:Int)*↑n,x i=stock i)
    (a : x (15*↑n)=true) : First x (30*n) :=
  first (b:=false) hn ⟨fun i q => (w _ q).trans (cycle (by omega)),a⟩

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
