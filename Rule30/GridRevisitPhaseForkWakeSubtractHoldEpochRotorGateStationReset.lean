import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRotorGateStationBorrow

/-!
Arithmetic writes the raw flag on a chosen western continuation.
Immediately after that write the whole infinite row is the requested
continuation with just site −1 raised. The late erasure diagnostic
therefore recovers the whole continuation, including its future.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station.Borrow
open HiddenTile (Strip)
open HiddenTile.Relay (put)
open HiddenTile.Restart (under Past Bar)
open HiddenFollow.Phase (eff)
open HiddenFollow.Phase.Rest (body)
open LampStop.Octave.Half.Band (Layer)
open Ruler (frame)
set_option maxHeartbeats 2700000
set_option maxRecDepth 4400

def along (t : Nat) := eff ((command .borrow true).phase t)
def load (y : Row) (m : Nat) : Row := fun i =>
  if i<point m-22 then under along (-2) (pulse m) y i else input m true i
def limit (i : Int) :=
  if i<292 then (Table.layer 37).testBit (i-20).toNat
  else (body (phase ((i-292).toNat/246)+12)).testBit ((i-292).toNat%246)

variable {x y : Row} {j : Int} {m t : Nat}

theorem face (h : Field x j 0) (a : j+↑t=20) (b : t%68=12) (i : Int) (l : 20≤i) :
    run x t i=limit i := by
  have p := h.forever t
  rw [limit]
  split
  · have e := p.1 (i-20).toNat (by omega)
    rw [frame,show j+↑(i-20).toNat+↑t=i by omega,Table.layer,
      show (25+t)%68=37%68 by omega] at e
    exact e
  have q := p.2 ((i-292).toNat/246) ((i-292).toNat%246) (by omega)
  rw [frame,show place j ((i-292).toNat/246)+↑((i-292).toNat%246)+↑t=i by
    unfold place;omega,body,show (phase ((i-292).toNat/246)+t)%34=
      (phase ((i-292).toNat/246)+12)%34 by omega] at q
  exact q

theorem loaded (y : Row) (m : Nat) : Ready (load y m) (point m) .borrow true := by
  constructor
  · apply Field.load
    intro i l
    rw [load,if_neg (by omega),input,board,if_neg (by unfold point at l;omega),
      if_neg (by unfold point at l;omega)]
    rfl
  intro i l
  rw [load,if_neg (by omega)]
  exact (prepared .borrow m true).2 i l

theorem behind (y : Row) (m : Nat) (i : Int) (l : i< -2) : run (load y m) (pulse m) i=y i := by
  have a := (aligned m).2
  apply Switch.restore (u:=along) (j:= -2) _ _ i l
  · intro k v
    rw [load,if_pos (by omega)]
  rw [show (-2:Int)-↑(pulse m)=point m-22 by omega]
  intro n _
  have h := loaded y m
  refine ⟨_,?_,rfl⟩
  intro k b
  exact h.2.phase h.1.supply n k (by omega)

theorem written (h : Ready x (point m) .borrow true) :
    Strip (run x (pulse m)) (-2) 22 0x1f6cf7 := by
  have a := (aligned m).2
  have e : ∀w : Word,w.value=0 → w.seed=0x29f10a := by
    rintro ⟨⟨_|_,_|_,_|_⟩,_|_⟩ <;> decide
  have p := (read h).1
  rw [At,e _ (result m true).1] at p
  have z := fly p (by decide : 0x29f10a<2^22) (h.1.supply.tail (turn m) 148)
  rw [show Layer free 22 0x29f10a 148=0x1f6cf7 by decide +kernel,←Ruler.add] at z
  intro i l
  have q := z i l
  rw [frame,show 272*turn m+148=pulse m by rfl,show point m-↑(22:Nat)+↑i+↑(pulse m)= -2+↑i by omega] at q
  exact q

theorem equals (h : Ready x (point m) .borrow true) (i : Int) (l : -2≤i) :
    run x (pulse m) i=put (atFlag 0 false) (-1) true i := by
  by_cases b : 20≤i
  · rw [put,if_neg (by omega),face h.1 (aligned m).2 (by unfold pulse;omega) _ b,atFlag,
      face (prepared .enable 0 false).1 (by decide) (by decide) _ b]
  let r := (i+2).toNat
  have a : r<22 := by unfold r;omega
  have p := written h r a
  have q := dispatch 0 false (1+r) (by omega)
  rw [show -2+↑r=i by unfold r;omega] at p
  rw [show -3+↑(1+r:Nat)=i by unfold r;omega] at q
  have d : ∀z,∀v : Fin 22,(0x1f6cf7:Nat).testBit v.val=
      if v.val=1 then true else (code false z).testBit (1+v.val) := by decide
  rw [put,p,q,d (echo (board .enable 0 false (port .enable 0-23)) 0) ⟨r,a⟩]
  simp only [show i= -1 ↔ r=1 by unfold r;omega]

theorem reset (g : ∀i,-2≤i → y i=atFlag 0 false i) (m : Nat) :
    run (load y m) (pulse m)=put y (-1) true ∧ erase (load y m) m=y := by
  have e : run (load y m) (pulse m)=put y (-1) true := by
    funext i
    by_cases a : i< -2
    · rw [behind y m i a,put,if_neg (by omega)]
    rw [equals (loaded y m) i (by omega),put,put,g _ (by omega)]
  refine ⟨e,?_⟩
  rw [erase,e]
  funext i
  by_cases a : i= -1
  · rw [a,put,if_pos rfl,g _ (by decide),signal]
  rw [put,if_neg a,put,if_neg a]

def source (m : Nat) := load (atFlag 0 false) m

theorem source_west (m : Nat) : Past (source m) (-9307-4*↑(pulse m)) := by
  have w : Past (atFlag 0 false) (-9307) := by
    intro i l
    have z : Bar (board .enable 0 false) 0 (i-↑(decision 0)) (-9308) := by
      intro k _ h
      exact west _ _ _ _ (by unfold date;rw [delay];omega)
    exact z.move (by decide) (decision 0) i (by omega) (by omega)
  have e := (aligned m).2
  intro i l
  rw [source,load,if_pos (by omega)]
  exact w.underneath (j:= -2) (by decide) along (pulse m) i l

theorem source_east (m : Nat) (i : Int) (l : point m+272≤i) :
    source m (i+4182)=source m i := by
  rw [source,load,if_neg (by omega),load,if_neg (by omega)]
  exact east .borrow m true i l

theorem recover (m : Nat) :
    run (source m) (pulse m)=put (atFlag 0 false) (-1) true ∧
    erase (source m) m=atFlag 0 false := reset (fun _ _ => rfl) m

theorem permanent (m : Nat) (d : Bool) :
    detector.eventually (put (run (source m) (pulse m)) (-1) d) ↔ d=true := by
  cases d
  · constructor
    · rintro ⟨t,e⟩
      change detector.fires (run (erase (source m) m) t) at e
      rw [(recover m).2,atFlag,←run_add] at e
      exact False.elim (silent .enable 0 _ e)
    intro e
    contradiction
  refine ⟨fun _ => rfl, fun _ => ⟨3,?_⟩⟩
  have e : put (run (source m) (pulse m)) (-1) true=put (atFlag 0 false) (-1) true := by
    rw [(recover m).1]
    funext i
    simp only [put]
    split <;> rfl
  rw [e]
  exact (select 0 false true 3 (by decide)).2 ⟨rfl,rfl⟩

theorem underflow (m : Nat) :
    ((operand true).roll (turn m)).value=0 ∧
    run (source m) (pulse m) (-1)=true ∧
    detector.fires (run (source m) (pulse m+3)) ∧
    (∀t,t<pulse m+3 → ¬detector.fires (run (source m) t)) ∧
    (∀t,¬detector.fires (run (erase (source m) m) t)) ∧
    run (source m) (pulse m+124) 122=true ∧
    run (erase (source m) m) 124 122=false := by
  have h : Ready (source m) (point m) .borrow true := loaded _ _
  have a := read h
  refine ⟨(result m true).1,a.2.1,?_,?_,?_,a.2.2⟩
  · rw [run_add,(recover m).1]
    exact (select 0 false true 3 (by decide)).2 ⟨rfl,rfl⟩
  · intro t l
    rw [fires]
    rw [(aligned m).1] at l
    exact h.early l
  intro t e
  exact Bool.false_ne_true ((permanent m false).1 ⟨t,e⟩)

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Rotor.Gate.Station.Borrow
