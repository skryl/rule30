import Rule30.CompassBellApertureSevenSoundPortRivetLedgerRoute

/-! The entire inverse fit uses the same periodic guide for every
word of a fixed length. Two equal low rays isolate all earlier
western cells. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Ledger
open Rule30.HiddenTile Rule30.HiddenTile.Pace
open Ruler (frame)

def guide (j : Int) : Row := fun i=>lane false 0 (i-j)
def base (n m k : Nat) := Pin.install (due m k) n (guide (origin n m k))
def Below (x y : Row) (j : Int) := ∀i<j,x i=y i

variable {x y : Row} {j : Int} {m n k t : Nat}

theorem stream (j : Int) (t : Nat) (i : Int) :
    frame (guide j) t i=lane false t (i-j) := by
  induction t generalizing i with
  | zero => rw [Ruler.origin];rfl
  | succ t ih =>
    rw [HiddenTile.advance,ih,ih,ih,show i+1-j=i-j+1 by omega,
      show i+2-j=i-j+2 by omega]
    exact (lane_next t (i-j)).symm

theorem complete (n m k : Nat) (u : Nat) (l : u≤due m k) :
    Edge (frame (base n m k) u) (origin n m k) u := by
  intro i a
  have q := stream (origin n m k) u (origin n m k+↑i)
  rw [frame] at q
  rw [frame,base,Pin.above _ _ _ _ l _ (by unfold origin;omega),q,
    show origin n m k+↑i-origin n m k=↑i by omega,lane,
    show (↑i%26:Int).toNat=i by omega,
    show (4:Nat)=2^2 by decide,Nat.testBit_mod_two_pow]
  simp [a]

theorem step (h : Below x y j) (e : ∀r<2, r≥0 → x (j+r)=y (j+r)) :
    Below (Rule30.step x) (Rule30.step y) (j+1) := by
  have g (i : Int) (l : i<j+2) : x i=y i := by
    by_cases a : i<j
    · exact h _ a
    simpa only [show j+(i-j)=i by omega] using e (i-j) (by omega) (by omega)
  intro i a
  rw [Rule30.step,Rule30.step,g _ (by omega),g _ (by omega),g _ (by omega)]

theorem advance (h : Below x y j)
    (e : ∀u<t,∃p, Edge (frame x u) j p ∧ Edge (frame y u) j p) :
    Below (run x t) (run y t) (j+↑t) := by
  induction t with
  | zero => simpa only [run,Int.natCast_zero,Int.add_zero] using h
  | succ t ih =>
    rw [run,run,show j+↑(t+1:Nat)=j+↑t+1 by omega]
    apply step (ih (fun u l=>e u (by omega)))
    intro r l g
    obtain ⟨p,a,b⟩ := e t (by omega)
    have z := (a r.toNat (by omega)).trans ((b r.toNat (by omega)).symm)
    rwa [frame,frame,show j+↑r.toNat+↑t=j+↑t+r by omega] at z

theorem slot (h : Below x (base n m k) (origin n m k))
    (e : ∀u<due m k,Edge (frame x u) (origin n m k) u) :
    Pin.Prepared x (due m k) n := by
  have a := advance (t:=due m k) h (fun u l=>⟨u,e u l,complete _ _ _ _ (by omega)⟩)
  intro i l
  rw [a i (by unfold origin Pin.site;omega)]
  exact Pin.installed _ _ _ i l

end Ledger

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
