import Rule30.TagRelaySixteenWave

/-! A sparse temporal detector tolerates arbitrary material east of
the initial 817-bit guarded packet, with no change of timing. -/
namespace Rule30.TagRelay.Sixteen
open HiddenTile.Holly.Home.Four (Nibble)
open Rotor.Front.Pair.Compass (bit)

variable {i j : Nibble} {x : Row} {t : Nat}

def lastLow (x : Row) (t : Nat) :=
  run x t 0=false ∧ ∀k : Nat,0<k → k≤25 → run x (t+101*k) 0=true

def aligned (x : Row) (t : Nat) :=
  run x (t+2582) 0=wave 2582 ∧ run x (t+2591) 0=wave 2591 ∧
  run x (t+2642) 0=wave 2642

theorem Trigger.low (h : Trigger x i) : run x (due i) 0=false := by
  rw [←Nat.add_zero (due i),h.wave]
  decide

theorem Trigger.high (h : Trigger x i) (k : Nat) (l : 0<k) :
    run x (due i+101*k) 0=true := by
  rw [h.wave,tail (by omega),bit.same (j:=93) (by omega)]
  decide

theorem Trigger.last (h : Trigger x i) : lastLow x (due i) :=
  ⟨h.low,fun k l _ => h.high k l⟩

private theorem onClock (h : Trigger x i) (p : lastLow x t) (e : t%101=due i%101) :
    t=due i := by
  have u := timing i
  by_cases a : t<due i
  · let k := (due i-t)/101
    have q := p.2 k (by unfold k;omega) (by unfold k;omega)
    rw [show t+101*k=due i by unfold k;omega,h.low] at q
    contradiction
  by_cases b : due i<t
  · let k := (t-due i)/101
    have q := h.high k (by unfold k;omega)
    rw [show due i+101*k=t by unfold k;omega,p.1] at q
    contradiction
  omega

/-- It suffices to read the sixteen candidate dates and take the last
low. Before the correct date, any number of lows may occur. -/
theorem Trigger.label (h : Trigger x i) (j : Nibble) :
    (run x (due j) 0=false ∧ ∀k : Nibble,due j<due k → run x (due k) 0=true) ↔ j=i := by
  have a := timing i
  have clock (u v : Nibble) (e : due u<due v) :
      ∃m : Nat, 0<m ∧ due v=due u+101*m := by
    have b := timing u
    have c := timing v
    exact ⟨delay u-delay v,by omega,by omega⟩
  constructor
  · rintro ⟨b,c⟩
    rw [←due_inj]
    by_cases e : due i<due j
    · obtain ⟨m,l,r⟩ := clock i j e
      rw [r,h.high m l] at b
      contradiction
    by_cases e : due j<due i
    · have v := c i e
      rw [h.low] at v
      contradiction
    omega
  rintro rfl
  refine ⟨h.low,fun k l => ?_⟩
  obtain ⟨m,p,q⟩ := clock j k l
  rw [q,h.high m p]

private theorem synchronize : ∀a : Fin 101,
    bit (93+10*(a.val+2582))=wave 2582 →
    bit (93+10*(a.val+2591))=wave 2591 →
    bit (93+10*(a.val+2642))=wave 2642 → a.val=0 := by
  decide +kernel

theorem Trigger.sparse (h : Trigger x i) (t : Nat) :
    lastLow x t ∧ aligned x t ↔ t=due i := by
  constructor
  · rintro ⟨v,a,b,c⟩
    apply onClock h v
    have q := timing i
    let k : Fin 101 := ⟨(t+101*26-due i)%101,by omega⟩
    have equal (u : Nat) (l : 2582≤u) : bit (93+10*(k.val+u))=run x (t+u) 0 := by
      rw [show t+u=due i+(t+u-due i) by omega,h.wave,tail (by omega)]
      apply bit.same
      unfold k
      dsimp
      omega
    have z := synchronize k ((equal 2582 (by decide)).trans a)
      ((equal 2591 (by decide)).trans b) ((equal 2642 (by decide)).trans c)
    unfold k at z
    dsimp at z
    omega
  rintro rfl
  exact ⟨h.last,h.wave _,h.wave _,h.wave _⟩

end Rule30.TagRelay.Sixteen
