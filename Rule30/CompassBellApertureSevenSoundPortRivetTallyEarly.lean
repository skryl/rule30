import Rule30.CompassBellApertureSevenSoundPortRivetTallyView

/-! A fixed 46-site panel. No restriction on the upper
continuation. Ticks 0,1,2,11,12,13 display the first six
source states. The next eight ticks are autonomous. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Tally

def panel (p : Data) := Plan.Packed.join 1 21 0x13f683 (lane p)
def sample (p : Data) (t i : Nat) := (evolve (panel p) t).testBit (21-t+i)

variable {x : Row} {d : Int} {p : Data}

theorem Start.bits (h : Start x d p) : x (d+11)=p.1 ∧ x (d+17)=p.2 := by
  have a := (h.code 10 (by decide)).symm
  have b := (h.code 16 (by decide)).symm
  rw [show d+1+↑(10:Nat)=d+11 by omega] at a
  rw [show d+1+↑(16:Nat)=d+17 by omega] at b
  rw [a,b]
  rcases p with ⟨u,v⟩
  cases u <;> cases v <;> decide

theorem Start.packed (h : Start x d p) : Has x (d-20) 67 (panel p) := by
  have a : Has x (d-20) 21 0x13f683 := by
    have check : ∀i : Fin 21,(0x13f683:Nat).testBit i.val=ground 8 (20-i.val) :=
      by decide +kernel
    intro i l
    rw [show d-20+i=d-↑(20-i:Nat) by omega,h.lower]
    exact check ⟨i,l⟩
  exact a.append (by rw [show d-20+↑(21:Nat)=d+1 by omega];exact h.code)

theorem Start.window (h : Start x d p) {t i : Nat} (u : t≤21) (v : t+i<46) :
    run x t (d+1+i)=sample p t i := by
  have a := (h.packed.after (m:=67-2*t) t (by omega)) (21-t+i) (by omega)
  rw [show d-20+↑t+↑(21-t+i:Nat)=d+1+i by omega] at a
  exact a.symm

theorem first : ∀a b : Bool,∀k : Fin 6,
    early (fun i=>sample (a,b) (warm k.val) i.val) k.val=(current (a,b) k.val).tape := by
  decide +kernel

theorem Start.early (h : Start x d p) {k : Nat} (l : k<6) :
    view x d k=(current p k).tape := by
  have lt : ∀i : Fin 6,warm i.val≤13 := by decide
  have g : warm k≤13 := lt ⟨k,l⟩
  have e : (fun i : Fin 29=>run x (warm k) (d+1+↑i.val))=
      fun i : Fin 29=>sample p (warm k) i.val := by
    funext i
    exact h.window (by omega) (by omega)
  rw [view,time,if_pos (by omega),read,if_pos l,e]
  exact first p.1 p.2 ⟨k,l⟩

theorem Start.receives (h : Start x d p) : trace x d 8 21 := by
  have verify : ∀a b : Bool,∀i : Fin 21,
      Canal.clock (8+i.val)=false → sample (a,b) i.val 0=false := by decide +kernel
  have dark (i : Nat) (l : i<21) (g : Lower (run x i) d (8+i)) :
      ¬hit (run x i) d := by
    rintro ⟨s,r⟩
    have e := h.window (i:=0) (t:=i) (by omega) (by omega)
    rw [Int.natCast_zero,Int.add_zero,r,verify p.1 p.2 ⟨i,l⟩ (g.current.symm.trans s)] at e
    contradiction
  have fit (i : Nat) (l : i≤21) : Lower (run x i) d (8+i) := by
    induction i with
    | zero => exact h.lower
    | succ i ih =>
      have g := ih (by omega)
      exact g.next (dark i l g)
  exact ⟨fun i l=>⟨fit i (by omega),dark i l (fit i (by omega))⟩,fit 21 (by decide)⟩

end Tally

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
