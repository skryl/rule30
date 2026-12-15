import Rule30.CompassBellCrestFocusLogic

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind
open Packet Plan.Packed

variable {x : Row} {b : Int} {t j : Nat}

theorem Start.reads (h : Start x b) : gate x b 0=request x b := by
  obtain ⟨v,p⟩ := stateAt (t:=0) h (fun i l => by omega)
  obtain ⟨s,u⟩ := p.prefix
  obtain ⟨w,q⟩ := packet x (b+1+↑(5:Nat)) 7
  have e := h.sweeps (s.append q) (t:=10) (by decide) 1 (by decide)
  rw [values v p.2.1 w,show b+1+↑(1:Nat)=b+2 by omega] at e
  rw [gate,request,show decode x b=v.1 from u,data,←e]
  rw [q 0 (by decide),q 1 (by decide),q 2 (by decide),q 3 (by decide),
    q 4 (by decide),q 5 (by decide),q 6 (by decide)]
  congr 2 <;> omega

def flags (x : Row) (b : Int) (j : Nat) := request (run x (13*j)) b
def before (x : Row) (b : Int) (j : Nat) := ∀ i<j,flags x b i=false
def trigger (x : Row) (b : Int) (j : Nat) := before x b j ∧ flags x b j=true

theorem Start.samples (h : Start x b) (p : Quiet x b (13*j)) :
    gate x b j=flags x b j := by
  rw [flags,←(h.reset p).reads,gate,gate,←run_add]

theorem Start.prior (h : Start x b) (j : Nat) :
    Quiet x b (13*j) ↔ before x b j := by
  induction j with
  | zero => simp [Quiet,before]
  | succ j ih =>
    rw [h.block]
    constructor
    · rintro ⟨p,u⟩ i l
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with l|rfl
      · exact ih.mp p _ l
      exact (h.samples p).symm.trans u
    intro e
    have p := ih.mpr (fun i l => e _ (by omega))
    exact ⟨p,(h.samples p).trans (e _ (by omega))⟩

theorem Start.first (h : Start x b) (t : Nat) :
    Canal.First x b t ↔ ∃ j,t=13*j+11 ∧ trigger x b j := by
  constructor
  · rintro ⟨u,p⟩
    have e := h.phase p u
    let j := t/13
    have w : t=13*j+11 := by unfold j;omega
    have q := (show Quiet x b t from p).shorten (show 13*j≤t by omega)
    refine ⟨j,w,(h.prior j).mp q,?_⟩
    rw [←h.samples q,←h.test q,←w]
    exact u
  rintro ⟨j,rfl,s,e⟩
  have q := (h.prior _).mpr s
  exact ⟨(h.test q).mpr ((h.samples q).trans e),h.extend q (by omega)⟩

theorem Start.silent (h : Start x b) :
    (∀ t, ¬hit (run x t) b) ↔ ∀ j, flags x b j=false := by
  constructor
  · intro p j
    exact (h.prior (j+1)).mp (fun i _ => p i) _ (by omega)
  intro p t
  exact (h.prior (t+1)).mpr (fun i _ => p i) _ (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind
