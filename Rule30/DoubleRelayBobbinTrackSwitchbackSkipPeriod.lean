import Rule30.DoubleRelayBobbinTrackSwitchbackSkipRun
import Rule30.HiddenTileBirchTail

/-! Repeating any finite block list requires only an ultimately periodic
western background. Agreement does not require the ports, arrival dates
or answers to repeat. -/
namespace Rule30.TrackChime.Switchback.Fork.Skip
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}

def total (w : Waits) (j : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total w j k+duration w (j+k)

def Loops (w : Waits) (j k : Nat) := 0<k ∧ ∀n,j≤n → w (n+k)=w n

variable {w : Waits} {j k : Nat}

theorem positive (h : Loops w j k) : 0<total w j k := by
  cases k
  · exact False.elim (Nat.lt_irrefl 0 h.1)
  rw [total,duration];omega

theorem repeating (h : Loops w j k) :
    wire w (j+k)=wire w j := by
  have a (m n : Nat) (l : j≤n) : layers w (n+k) m=layers w n m := by
    induction m generalizing n with
    | zero => simp [layers]
    | succ m ih =>
      rw [layers,layers,block,block,h.2 n l,Nat.add_right_comm n k,ih (n+1) (by omega)]
  funext s
  rw [wire,wire,a _ _ (Nat.le_refl j)]

theorem cycle (a : Ready x (wire w j) i) (l : Inlet i) :
    ∃r,Inlet r ∧ Ready (run x (duration w j)) (wire w (j+1)) r := by
  have q := (forward a l).1
  have active (v : Bool) (e : routeTo i=saved v) :
      ∃r,Inlet r ∧ Ready (run x (duration w j)) (wire w (j+1)) r := by
    rw [e] at q
    rw [duration,run_add]
    exact ⟨_,by cases sense (run x (pre w j)) v <;> unfold Inlet <;> decide,(round q).1⟩
  rcases l with e|e|e
  · subst i
    rw [duration,run_add]
    exact ⟨6,Or.inr (Or.inr rfl),(dormant q).1⟩
  · exact active true (by subst i;rfl)
  exact active false (by subst i;rfl)

theorem cycles (a : Ready x (wire w j) i) (l : Inlet i) (k : Nat) :
    ∃r,Inlet r ∧ Ready (run x (total w j k)) (wire w (j+k)) r := by
  induction k with
  | zero => exact ⟨i,l,a⟩
  | succ k ih =>
    obtain ⟨r,p,q⟩ := ih
    rw [total,run_add]
    exact cycle q p

/-- The same return works on the west of any upstream producer
already exposing the requested input site. -/
theorem recurring {t : Nat} {z : Int} (a : Open w j (view (run x t) z) b)
    (h : Loops w j k) :
    Birch.Returns (view x (z-1)) (t+(left b+27757)) (total w j k) := by
  have s := write a
  obtain ⟨r,_,q⟩ := cycles s (by
    cases view (run x t) z (site b) <;> unfold Inlet <;> decide) k
  rw [repeating h] at q
  intro u g
  have e := (q.base (u-1) (by omega)).trans (s.base (u-1) (by omega)).symm
  simp only [Fir.view_run,view,←run_add] at e ⊢
  rw [show z-1+u=z+(u-1) by omega]
  exact e

theorem returns (a : Open w j x b) (h : Loops w j k) :
    Birch.Returns (view x (-1)) (left b+27757) (total w j k) := by
  have e : view (run x 0) 0=x := by funext i;rw [view,Int.zero_add];rfl
  rw [←e] at a
  simpa using recurring a h

theorem exterior (a : Open w j x b) (h : Loops w j k) :
    ∃s p,0<p ∧ s+p≤2^(2*((left b+27757)+total w j k))+1 ∧
      ∀y,Open w j y b → Birch.Exterior y s p := by
  obtain ⟨s,p,d,f,g⟩ := (returns a h).exterior (positive h)
  refine ⟨s+1,p,d,?_,?_⟩
  · rw [Nat.add_right_comm];exact Nat.add_le_add_right f 1
  intro y r u
  have e := g u
  rw [view,view,show (-1:Int)+(-1-↑(s+u+p))= -1-↑(s+1+u+p) by omega,
    show (-1:Int)+(-1-↑(s+u))= -1-↑(s+1+u) by omega] at e
  have z (i : Int) (l : i<0) : y i=x i := by
    have := (layout b).1
    have q := (r (i-site b) (by omega)).trans (a (i-site b) (by omega)).symm
    rw [view,view,show site b+(i-site b)=i by omega] at q
    exact q
  exact (z _ (by omega)).trans (e.trans (z _ (by omega)).symm)

theorem constant (d : Nat) (j : Nat) : Loops (fun _=>d) j 1 :=
  ⟨by decide,fun _ _=>rfl⟩

theorem growing (x : Row) (j : Nat) (b : Bool) (n : Nat) :
    let f := path id x j b n
    f.tick+147220+66441*(j+n)≤(move id x f).tick ∧
    interval id f.slot f.pin true+(147220+66441*(j+n+1))≤interval id f.slot f.pin false := by
  intro f
  have g : j+n≤f.slot := (rising id x j b n).1
  have p := (advances id x f).2
  rw [separation]
  simp only [id] at p ⊢
  omega

end Rule30.TrackChime.Switchback.Fork.Skip
