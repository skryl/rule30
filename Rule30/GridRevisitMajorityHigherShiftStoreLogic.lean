import Rule30.GridRevisitMajorityHigherShiftStoreStation
import Rule30.TransitWakeCarry

/-!
At the appointment the lower register is a prescribed word.
Four ticks later it toggles the newly delivered answer. Two
arbitrary lower addresses can provide a signed AND, independently
of the answer. Every future register update occurs in the orbit.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store
open Transit Transit.Wake
open Carrier (ray)
open Arithmetic (Tape)
set_option maxHeartbeats 1200000
set_option Elab.async false

def toggle (n i m : Nat) :=
  let f := Transit.Wake.phase seed (date n i m+1+7)
  Lag.lookup f f i

variable {x y : Row} {n i m k a c : Nat} {v : Tape} {b d : Bool}

theorem Serving.read (h : Serving x n i m v b) (q : Nat) (l : k≤i) :
    run (row x n i m) (date n i m+4*q) (site k-site i-↑(4*q:Nat))=
      Arithmetic.iterate (update4 (date n i m+1)) q (loadedWord v i b) k := by
  rw [locate]
  exact h.receive.compute q k (by omega)

theorem Serving.toggle (h : Serving x n i m v b) :
    run (row x n i m) (date n i m+4) (-4)=(b ^^ Store.toggle n i m v) := by
  have q := h.read 1 (Nat.le_refl i)
  have g : Arithmetic.Agree i (loadedWord v i b) v := by
    intro j l;rw [loadedWord,if_neg (by omega)]
  rw [show (4:Nat)*1=4 by decide,show site i-site i-↑(4:Nat)= -4 by omega] at q
  rw [q]
  change update4 _ (loadedWord v i b) i=_
  rw [update4,Lag.advance,Lag.lookup.low _ _ _ _ _ g,loadedWord,if_pos rfl]
  rfl

theorem gate (n i m : Nat) (l : a<c) (g : c<i) :
    ∃aux : Tape,∃s r z : Bool,∀ (x : Row) (b u w : Bool),
      Serving x n i m (Lag.branch aux a c (u ^^ s) (w ^^ r)) (b ^^ z) →
        let y := row x n i m
        let t := date n i m
        run y t (site a-site i)=(u ^^ s) ∧ run y t (site c-site i)=(w ^^ r) ∧
          run y t 0=(b ^^ z) ∧ run y (t+4) (-4)=(b ^^ (u && w)) := by
  have h := seed.mark.digital (date n i m+1+7)
  obtain ⟨aux,s,r,z,q⟩ := Lag.gate (Lag.lookup.odd h h i) l g
  refine ⟨aux,s,r,z,fun x b u w p=>?_⟩
  dsimp only
  rw [p.lower (by omega : a<i),p.lower g,p.station.received,p.toggle,Store.toggle]
  have f := q (u ^^ s) (w ^^ r)
  simp only [f,Bool.xor_left_inj,Bool.xor_assoc,Bool.xor_self,Bool.xor_false,Bool.false_xor]
  simp [Lag.branch,show c≠a by omega]

theorem Serving.change (h : Serving x n i m v b) (g : Serving y n i m v d) (q : Nat) :
    let X := run (row x n i m) (date n i m+q)
    let Y := run (row y n i m) (date n i m+q)
    (X (-↑q) ^^ Y (-↑q))=(b ^^ d) ∧ ∀j< -↑q,X j=Y j := by
  dsimp only
  constructor
  · rw [show -↑q=site i-site i-↑q by omega,locate,locate]
    exact h.receive.delta g.receive q
  intro j l
  have a : j=site i+(j+↑q)-site i-↑q := by omega
  rw [a,locate,locate]
  have c : Carrier.Agree (site i-1) (ray x (date n i m)) (ray y (date n i m)) :=
    fun j e=>(h.receive.lower _ e).trans (g.receive.lower _ e).symm
  exact c.after _ _ (by omega)

theorem Serving.repeats (h : Serving x n i m v b) (q : Nat) :
    let t := clock i*2*q
    run (row x n i m) (date n i m+t) (-↑t)=b ∧
      run (row x n i m) (date n i m+(t+clock i)) (-↑(t+clock i:Nat))=(!b) := by
  dsimp only
  rw [show -↑(clock i*2*q:Nat)=site i-site i-↑(clock i*2*q:Nat) by omega,
    show -↑(clock i*2*q+clock i:Nat)=site i-site i-↑(clock i*2*q+clock i:Nat) by omega,
    locate,locate,h.receive.rail.flip,h.receive.remember]
  exact ⟨rfl,rfl⟩

theorem Serving.extends (h : Serving x n i m v b) (l : 15≤site i)
    (width start : Nat) (w : Tape) :
    let z := ray x (date n i m)
    ∃q,start≤q ∧ ∀a,Arithmetic.Agree width (signals z i (q+2^width*a)) w := by
  obtain ⟨q,c,_,r⟩ := (h.receive.mark l).free i width start w
  exact ⟨q,c,r⟩

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store
