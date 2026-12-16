import Rule30.ForwardLoomBeamStation
import Rule30.ForwardLoomSelvedgeSweep

/-! A whole stream of emitted Rule 110 values passes from site 7
of one stationary writer to site 7 of each subsequent receiver.
The same transfer also preserves the overlapping second update.
This reproduces both layers, without computing a third one. -/
namespace Rule30.ForwardLoom.Beam.Sweep
open HiddenTile.Holly.Home.Nine
open Braid.Scan (rule110 step110)

def board (v : Row) (j : Int) (m w p : Nat) := source (Selvedge.line v j m) w p
def reports (v : Row) (j : Int) (m w p t : Nat) :=
  ∃s,t=dist w p+s ∧ Selvedge.reports v j m s
def needed (m : Nat) := period*Selvedge.steps m+4964
def tick (k : Nat) := 356323*(k+4)+147444

variable {v : Row} {j : Int} {m w p r k t : Nat}

theorem bounded (v : Row) (j : Int) (m : Nat) : Bounded (Selvedge.line v j m) :=
  fun l u => Selvedge.east _ _ _ _ (by omega)

theorem fixed (v : Row) (j : Int) (m w p : Nat) :
    (∀i : Int,i< -Selvedge.margin (Selvedge.steps m)-25*↑(dist w p) →
      board v j m w p i=Selvedge.background i) ∧
    cap (board v j m w p) (10-↑(dist w p)) :=
  tails (bounded v j m) (Selvedge.initial _ _ _) w p

theorem interval (v z : Row) (j : Int) (m w p : Nat)
    (h : ∀i : Int,j-2≤i → i<j+↑m+2 → v i=z i) :
    board v j m w p=board z j m w p := by rw [board,board,Selvedge.interval _ _ _ _ h]

theorem last (v : Row) (j : Int) (m w p t : Nat) :
    (found (board v j m w p) t ↔ reports v j m w p t) ∧
    (detector.fires (run (board v j m w p) t) ↔ reports v j m w p t) := by
  have a := starts (bounded v j m) (Selvedge.initial _ _ _) w p t
  simpa only [dates,Selvedge.reportsAt] using a

theorem coveredAt (v : Row) (j : Int) (m : Nat) (q : r≤p) (b : t+4964≤w) :
    let x := station (board v j m w p) w r
    (found x (Time w p r+t) ↔ Selvedge.reports v j m t) ∧
    (detector.fires (run x (Time w p r+t)) ↔ Selvedge.reports v j m t) := by
  have a := covered (bounded v j m) (Selvedge.initial _ _ _) q t b
  simpa only [Selvedge.reportsAt] using a

theorem issued (a : k<m) (e : needed m≤w) : tick k+4964≤w := by
  unfold needed period Selvedge.steps at e
  unfold tick
  omega

theorem row (v : Row) (j : Int) (a : k<m) (e : needed m≤w) (q : r≤p) :
    let y := copy (board v j m w p) w p r
    let t := 356323*(k+4)
    y t 7=step110 v (j+↑k-1) ∧
    (!y t 4)=step110 v (j+↑k) ∧
    y (tick k) 7=step110 v (j+↑k+1) ∧
    (!y (t+184305) 4)=step110 (step110 v) (j+↑k) := by
  dsimp only
  have z {t : Nat} {i : Int} (b : ↑t-↑w≤i) := transfer (bounded v j m) q b
  unfold needed period Selvedge.steps at e
  rw [board,z (by omega),z (by omega),z (by unfold tick;omega),z (by omega)]
  exact Selvedge.row _ _ _ _ a

theorem fifo (v : Row) (j : Int) (a : k<m) (e : needed m≤w) (q : r≤p) :
    let x := board v j m w p
    run x (tick k) (loc w p 7)=step110 v (j+↑k+1) ∧
    run x (Time w p r+tick k) (loc w r 7)=run x (tick k) (loc w p 7) := by
  intro x
  have h := (row v j a e (Nat.le_refl p)).2.2.1
  rw [copy,Time,Nat.sub_self,show dist w 0=0 by rfl,Nat.zero_add] at h
  exact ⟨h,((row v j a e q).2.2.1).trans h.symm⟩

theorem separated (a : k<m) (e : needed m≤w) (q : r<p) :
    tick k<Time w p r := by
  have z := length w (r:=p-r) (by omega)
  have := issued a e
  unfold Time
  omega

def pairs (b c : Nat → Bool) : Row := fun j =>
  if j%3=1 then b (j/3).toNat else if j%3=2 then c (j/3).toNat else false

theorem independent (b c : Nat → Bool) (a : k<m) (e : needed (3*m)≤w) (q : r≤p) :
    copy (board (pairs b c) 0 (3*m) w p) w p r (tick (3*k)) 7=(b k || c k) := by
  rw [(row (pairs b c) 0 (m:=3*m) (k:=3*k) (by omega) e q).2.2.1,step110]
  have u : pairs b c (0+↑(3*k:Nat)+1-1)=false := by
    rw [pairs,if_neg (by omega),if_neg (by omega)]
  have v : pairs b c (0+↑(3*k:Nat)+1)=b k := by
    rw [pairs,if_pos (by omega),show ((0+↑(3*k:Nat)+1)/3:Int).toNat=k by omega]
  have z : pairs b c (0+↑(3*k:Nat)+1+1)=c k := by
    rw [pairs,if_neg (by omega),if_pos (by omega),show ((0+↑(3*k:Nat)+1+1)/3:Int).toNat=k by omega]
  rw [u,v,z]
  exact (show ∀x y,rule110 false x y=(x || y) by decide) _ _

end Rule30.ForwardLoom.Beam.Sweep
