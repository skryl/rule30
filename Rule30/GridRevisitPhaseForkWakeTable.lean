import Rule30.GridRevisitPhaseForkWakeTableMask
import Rule30.GridRevisitPhaseForkWakeHalfPort

/-!
A four-entry table on the second and third delay digits. A 272-cell
receiver turns a 34-clock pulse into a 68-clock departure. The 32 cells
to its west have a 272-tick cycle. At contact their phase selects an
entry. A live wake bit enables the reply on even counts.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Table
open HiddenFollow.Phase HiddenTile
open Ruler (frame)
open Relay (put)
open Half (time parity)
open LampStop.Octave.Half.Band (Flight Idle)
set_option exponentiation.threshold 400

def address (k : Nat) : Address := ⟨k/2%4,by omega⟩
def back (t : Nat) := (272-t%272)%272
def Placed (x : Row) (j : Int) (p t : Nat) (m : Mask) :=
  Plate x j p false ∧
  Strip x (j-3261-272) 272 (layer (back (t+2438))) ∧
  Strip x (j-3261-272-32) 32 (state m (back (t+2438)))
def Armed (x : Row) (j : Int) (k : Nat) (d : Bool) (m : Mask) :=
  Strip x (j-272) 272 (layer (start (parity k))) ∧
  Strip x (j-272-32) 32 (state m (34*k)) ∧
  Strip x j (room d) (head d)

variable {x : Row} {j : Int} {p t k : Nat} {m : Mask} {odd d u : Bool}

theorem stable (i : Nat) :
    layer i<2^272 ∧ eff (layer i)=clock i ∧
    ∀q : Fin 4,eff q.val=drive i →
      tick (2^272*q.val+layer i)%2^272=layer (i+1) := by
  have z := checked ⟨i%68,by omega⟩
  dsimp only [layer,clock,drive,pair] at z ⊢
  rw [Nat.mod_mod,show (18+i%68)%34=(18+i)%34 by omega,
    show (i%68+1)%68=(i+1)%68 by omega] at z
  exact z

private theorem wait (a b : Nat) (e : a%68=b%68)
    (s : Strip x (j-32) 32 (state m a))
    (h : Idle (fun i => clock (b+i)) x j t) :
    Strip (frame x t) (j-32) 32 (state m (a+t)) := by
  have step (i : Nat) :
      state m (a+i)<2^32 ∧ eff (state m (a+i))=edge m (a+i) ∧
      ∀q : Fin 4,eff q.val=clock (b+i) →
      tick (2^32*q.val+state m (a+i))%2^32=state m (a+(i+1)) := by
    have z := steady m (a+i)
    rw [Nat.add_assoc,clock,show (a+i)%68=(b+i)%68 by omega] at z
    exact z
  exact (LampStop.Octave.Half.Band.idle (c:=fun i => edge m (a+i)) (vAt:=fun i => state m (a+i))
    (by decide) step s h).1

theorem prepare (z : Plate x j p false)
    (y : Strip x (j-3261-272) 272 (layer (back (t+2438))))
    (a : Fetch.Signal x j p (t+34*k) d) :
    Strip (frame x (t+2438+34*k)) (j-3261-272) 272 (layer (start (parity k))) ∧
    Strip (frame x (t+2438+34*k)) (j-3261) (room d) (head d) ∧
    Idle (fun i => clock (back (t+2438)+i)) x (j-3261-272) (t+2438+34*k) := by
  obtain ⟨w,r⟩ := z.hide a
  let b := back (t+2438)
  have v : Idle (fun i => drive (b+i)) x (j-3261) (t+2438+34*k) := by
    intro i l
    exact (r i (by omega)).rephase (q:=18+(b+i)) (by
      have := a.phase
      unfold b back
      omega)
  have step (i : Nat) :
      layer (b+i)<2^272 ∧ eff (layer (b+i))=clock (b+i) ∧
      ∀q : Fin 4,eff q.val=drive (b+i) →
        tick (2^272*q.val+layer (b+i))%2^272=layer (b+(i+1)) := by
    rw [←Nat.add_assoc]
    exact stable _
  obtain ⟨s,f⟩ := LampStop.Octave.Half.Band.idle (vAt:=fun i => layer (b+i)) (by decide) step y v
  rw [layer,show (b+(t+2438+34*k))%68=start (parity k)%68 by
    have e : start (parity k)=34*(k%2) := (Half.phase k).1
    unfold b back
    omega] at s
  rw [show t+34*k+2438=t+2438+34*k by omega] at w
  exact ⟨s,w,f⟩

theorem Placed.arm (z : Placed x j p t m) (a : Fetch.Signal x j p (t+34*k) d) :
    Armed (frame x (t+2438+34*k)) (j-3261) k d m := by
  obtain ⟨s,w,f⟩ := prepare z.1 z.2.1 a
  let b := back (t+2438)
  have g := wait b b rfl z.2.2 f
  rw [same m (i:=b+(t+2438+34*k)) (j:=34*k) (by unfold b back;omega)] at g
  exact ⟨s,g,w⟩

theorem Armed.raw (h : Armed x j k d m) :
    Strip x j 33 0x1e92b8c32 ∧ x (j+33)=d :=
  ⟨h.2.2.trim (Nat.le_of_lt (entrance d).1) (entrance d).2.2.1,
    (h.2.2 33 (entrance d).1).trans (entrance d).2.1⟩

private theorem shifted (e t v n : Nat) :
    LampStop.Octave.Half.Band.Clear (fun i => clock (e+i)) n t v=
    LampStop.Octave.Half.Band.Clear clock n (e+t) v := by
  induction n generalizing t v with
  | zero => rfl
  | succ n ih =>
    rw [LampStop.Octave.Half.Band.Clear,LampStop.Octave.Half.Band.Clear,ih,Nat.add_assoc]

theorem fly {o : Bool} (w : Strip x (j-272) 272 (layer (start o)))
    (r : Strip x j (room d) (head d)) (b : Bool) :
    Flight (fun i => clock (start o+i)) (put x (j+33) b) (j-272)
      (229-start o) (size o d b) (detail o d b) := by
  have e : LampStop.Octave.Half.Band.Valid (fun i => clock (start o+i))
      0 (229-start o) (272+room d) (2^272*alter d b+layer (start o))
      (size o d b) (detail o d b) (cert o d b)=true := by
    rw [LampStop.Octave.Half.Band.Valid,shifted,Nat.add_zero]
    exact verified _ _ _
  have w : Strip (frame (put x (j+33) b) 0) (j-272) (272+room d)
      (2^272*alter d b+layer (start o)) := by
    rw [Ruler.origin]
    refine Pace.join ?_ (Cascade.edit r 33 b) (stable _).1
    intro i l
    rw [put,if_neg (by omega)]
    exact w i l
  have v := LampStop.Octave.Half.Band.flight
    (fun _ l => by omega) w e (fun _ => rfl)
  rwa [Nat.zero_add] at v

theorem Armed.flight (h : Armed x j k d m) (b : Bool) :
    Flight (fun i => clock (start (parity k)+i)) (put x (j+33) b) (j-272)
      (229-start (parity k)) (size (parity k) d b) (detail (parity k) d b) :=
  fly h.1 h.2.2 b

set_option maxHeartbeats 2000000 in
theorem active {a : Address} (s : Strip x j (size odd d u) (detail odd d u))
    (z : Strip x (j-32) 32 (inlet m a)) : frame x 42 (j-32)=read m a odd u := by
  have w := Pace.join z s (steady _ _).1
  have g : Packet.Has (Fir.view x (j-32)) 0 (32+size odd d u) (joined m a odd d u) := by
    intro i l
    rw [Fir.view,Int.zero_add]
    exact (w i l).symm
  obtain ⟨e,_⟩ := (TagRelay.Sixteen.Ending.begin g).advance (steps m a odd d u)
  rw [Tap.plane] at e
  have q := e 0 (by decide)
  rw [Int.zero_add,Int.ofNat_zero,Fir.view,Int.add_zero] at q
  exact q.symm.trans (by cases read m a odd u <;> decide)

theorem Armed.write (h : Armed x j k d m) (b : Bool) :
    let y := put x (j+33) b
    let t := 229-start (parity k)
    Strip (frame y t) (j-272) 20 (code (parity k) b) ∧
    Strip (frame y t) (j-272-32) 32 (inlet m (address k)) ∧
    frame y (t+42) (j-272-32)=read m (address k) (parity k) b := by
  have v := h.flight b
  have s : Strip (put x (j+33) b) (j-272-32) 32 (state m (34*k)) := by
    intro i l
    rw [put,if_neg (by omega)]
    exact h.2.1 i l
  have e : start (parity k)=34*(k%2) := (Half.phase k).1
  have g := wait (34*k) (start (parity k)) (by omega) s v.1
  have r : 34*k+(229-start (parity k))=time k := (Half.phase k).2.2
  have z : state m (time k)=inlet m (address k) := by
    exact same m (by unfold address time;dsimp only;omega)
  rw [r,z] at g
  refine ⟨v.2.trim (low_bits _ _ _).1 (low_bits _ _ _).2,g,?_⟩
  rw [Ruler.add]
  exact active v.2 g

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Table
