import Rule30.CouplerCurrentVeto

/-! The universal two-counter compiler, now on a single Flare
clock for each input. The selector still requires externally
recognized launches. The receiver uses only its own column
once armed inside any of the supported intervals. -/
namespace Rule30.Coupler.Current
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding bit
open Queue (launch)
open Queue.Fast (Clock raw)
open Queue.Flare (Base bit)
open QueueVeto.FuseLine (live pulse First)
open Return (prog)
open Beacon (Fires)
open Surge (mark scale rank)
set_option maxHeartbeats 410000
set_option maxRecDepth 6200
set_option Elab.async false

open Queue.Flare.Focus (age agedLoaded)
open Queue.Flare.Focus.Path (elapsed state)
open Weave.Counter (Program)
open Surge (selected index)
open Ruler (frame)
variable (P u : Word)

def reader := age (clock P) (epoch u)

theorem view (n : Nat) (i : Int) :
    frame ((encode P).row u) ((clock P).P*n) (i+offset P u)=(reader P u).row n i := by
  rw [installed,frame,place,reader,Queue.Flare.Focus.aged]

theorem ongoing (k : Nat) (h : Queue.Flare.Focus.Path.live (prog P) (Weave.input u) (k+1)) :
    let c := reader P u
    let t := elapsed (prog P) (Weave.input u) k
    let s := state (prog P) (Weave.input u) k
    c.State s t ∧ c.parse (c.row t) (3*k) s.tape=true ∧
      ∃v,0<v ∧ (∀d,c.RawMove (Queue.Fast.shape (prog P)) (c.row t) d ↔ d=v) ∧
        t+v=elapsed (prog P) (Weave.input u) (k+1) ∧ c.State (CTS.next s) (t+v) :=
  Queue.Flare.Focus.Path.move (agedLoaded _ (epoch u) (loaded P)) rfl h

def Outputs (w : Word) (i : Nat) :=
  let j := index i
  let Q := Track.Twin.Fixed.P
  (∀N,∃n,N≤n ∧ n<N+2^79 ∧ Report Q w j n) ∧
    ∀n a,a≤span Q j/4 → ¬Hear (run (cut Q w j n) a) (station Q w j n)

variable {m : Nat} (p : Program (Fin m)) (z : Two.Config (Fin m))

theorem transmit (d : Halts (Two.step p) (Two.stopped p) z) :
    ∃i,selected (Beacon.raw p z) i ∧ Outputs (Beacon.raw p z) i := by
  obtain ⟨i,g,f⟩ := Surge.sender p z d
  have l : 67≤index i := by unfold index;omega
  exact ⟨i,g,defer f.fires l,veto f.fires l⟩

theorem blocked (d : ¬Halts (Two.step p) (Two.stopped p) z) (i : Nat)
    (g : selected (Beacon.raw p z) i) (n a : Nat)
    (l : a≤span Track.Twin.Fixed.P (index i)/4) :
    ¬Heard Track.Twin.Fixed.P (Beacon.raw p z) (index i) n a :=
  silence (Surge.silent p z d i g).1 (by unfold index;omega) n a l

theorem fixed :
    (∃i n,selected (Beacon.raw p z) i ∧
      Heard Track.Twin.Fixed.P (Beacon.raw p z) (index i) n 0)
      ↔ Halts (Two.step p) (Two.stopped p) z := by
  constructor
  · rintro ⟨i,n,g,h⟩
    exact Classical.byContradiction (fun d => blocked p z d i g n _ (Nat.zero_le _) h)
  intro d
  obtain ⟨i,g,w⟩ := transmit p z d
  obtain ⟨n,_,_,q⟩ := w.1 0
  exact ⟨i,n,g,q.2 _ (Nat.zero_le _)⟩

end Rule30.Coupler.Current
