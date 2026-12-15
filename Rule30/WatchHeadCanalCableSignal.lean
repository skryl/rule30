import Rule30.WatchHeadCanalCableReceive

/-! The ambient bit at the moving boundary is periodic. A mark
is exactly a discrepancy from that ambient value and the detector
can receive its discrepancy through arbitrary later interference. -/
namespace Rule30.Cable
open ForwardLoom.Balance (Station Setup keepBelow)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Carrier (ray)
open ForwardLoom.Scale (detector)

def site (s : Station) (u : Nat) := s.point+↑(s.ticks-u)
def Fresh (s : Station) (x : Row) (u : Nat) := ∀i<site s u,x i=run (idle s) u i

variable (s : Station) {x : Row} {y : Nat → Row} {u : Nat}

theorem position (t : Nat) (a : t≤s.ticks) : site s t=anchor s+port t := by
  unfold site anchor port
  omega

theorem fresh (h : joins x u) (g : 30*u≤s.ticks) :
    Fresh s (run (join s x) u) u := by
  intro i hi
  apply agreement s h g
  unfold front cut anchor
  unfold site at hi
  omega

theorem property {x : Row} (g : 30*u≤s.ticks) :
    run (join s x) u (site s u)=run x u (port u) := by
  rw [position s _ (by omega),carries _ _ _ _
    (by unfold anchor port ForwardLoom.Balance.Station.ray;omega)]
  congr 1
  omega

theorem dark (x : Row) (h : Fresh s x u)
    (i : Int) (l : s.ray+↑u≤i) (r : i<site s u) :
    x i=ray cold u (i+↑u-anchor s) := by
  rw [h _ r,lineAfter s u i l,ray]
  congr 1
  omega

theorem transport (a : u≤s.ticks) (h : Fresh s (y 0) u)
    (f : Sluice.Front y (site s u) (s.ticks-u)) (t : Nat) (e : t≤s.ticks-u) :
    (y t (site s u-↑t) ^^ ray cold (u+t) 1)=(y 0 (site s u) ^^ ray cold u 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have z (k : Int) (r : 1≤k) (q : k≤2) :
        y t (site s u-↑t-k)=ray cold (u+t) (1-k) := by
      rw [f.west (x:=run (idle s) u) h t (by omega) _ (by omega),←run_add,
        lineAfter s _ _ (by unfold site ForwardLoom.Balance.Station.ray;omega),ray]
      congr 1
      unfold site anchor
      omega
    rw [f t e _ (by omega),step,show site s u-↑(t+1)=site s u-↑t-1 by omega,
      show site s u-↑t-1-1=site s u-↑t-2 by omega,Int.sub_add_cancel,z 2 (by omega) (by omega),
      z 1 (by omega) (by omega),←Nat.add_assoc,Carrier.advance,
      show (1:Int)-1=0 by decide,zero]
    simpa [localRule,Bool.xor_assoc,Bool.xor_left_comm] using ih (by omega)

theorem relay (a : u≤s.ticks) (h : Fresh s (y 0) u)
    (f : Sluice.Front y (site s u) (s.ticks-u)) :
    let d := s.ticks-u
    (∀t≤d,¬detector.fires (y t)) ∧ Setup (y d) s.tape s.threshold ∧
    (y d s.point ^^ ray cold s.ticks 1)=(y 0 (site s u) ^^ ray cold u 1) := by
  let d := s.ticks-u
  have z : site s u-↑d=s.point := Int.add_sub_cancel _ _
  have p : 0<s.point := by
    have := s.far
    unfold ForwardLoom.Balance.Station.point ForwardLoom.Scale.pin
    omega
  have q : Setup (run (idle s) s.ticks) s.tape s.threshold := by
    rw [idle,(s.restored _).1]
    exact ForwardLoom.Balance.ready ..
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [f.shadow h (by omega) _ ht,←run_add]
    exact s.before _ (by omega)
  · apply keepBelow q
    intro i hi
    change i<s.point at hi
    rw [f.west h d (by omega) i (by omega),←run_add,show u+d=s.ticks by omega]
  have r := transport s a h f d (by omega)
  rwa [z,show u+d=s.ticks by omega] at r

theorem detects (m : Nat) {u : Nat} (a : u≤(Sluice.station m).ticks)
    (h : Fresh (Sluice.station m) (y 0) u)
    (f : Sluice.Front y (site (Sluice.station m) u) ((Sluice.station m).ticks-u)) :
    let s := Sluice.station m
    let d := s.ticks-u
    (∀t≤d,¬detector.fires (y t)) ∧ ∀t,detector.fires (run (y d) t) ↔
      t=Sluice.residual m ∧ y 0 (site s u)≠ray cold u 1 := by
  have q := relay _ a h f
  have v : 4∣(Sluice.station m).ticks := by
    rw [Sluice.deadline,Sluice.scale]
    exact Nat.pow_dvd_pow 2 (by omega : 2≤24*m+65)
  have b := q.2.2
  rw [normal v,quiet,Bool.xor_false] at b
  refine ⟨q.1,?_⟩
  intro t
  rw [Sluice.release m q.2.1,b]
  exact and_congr_right fun _ => by simp

end Rule30.Cable
