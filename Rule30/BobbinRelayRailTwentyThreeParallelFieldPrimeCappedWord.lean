import Rule30.BobbinRelayRailTwentyThreeParallelFieldPrimeCappedSignal

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
A threshold comparison through one fixed fifteen-cell word. It contains no
count-dependent scan by an observer. A failed threshold is permanently
silent after the cutoff.
-/

namespace Field.Pair.Prime.Capped
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Rotor
open Rotor.Cap (detector)
open Rule30.Selector.Weighted.Receiver.Live (bell)

variable {α : Type} {x y s : Tape} {n b q e t : Nat}

open HiddenTile.Restart (Past Bar under realized)

def board (x : Tape) (n b e : Nat) : Row := fun p =>
  if p < -↑(stop e) then under Cap.drive 0 (stop e) Cap.checker p else station x n b p

theorem wiring (x : Tape) (n b e : Nat) (p : Int) :
    board x n b e p=
      if p < -↑(stop e) then under Cap.drive 0 (stop e) Cap.checker p
      else Terminal.board x n b 2 (-10984+p) := rfl

theorem west (x : Tape) (n b e : Nat) : Past (board x n b e) (-4*↑(stop e)) := by
  have a : Past Cap.checker 0 := fun _ _ => rfl
  intro i h
  rw [board,if_pos (by omega)]
  exact a.underneath (j:=0) (by omega) Cap.drive (stop e) i (by omega)

theorem east (x : Tape) (n b e : Nat) (p : Int) (h : 10984+↑(Terminal.origin n 2)<p) :
    board x n b e p=false := by
  rw [wiring,if_neg (by omega)]
  exact Terminal.exterior _ _ _ _ _ (by omega)

theorem front {p : Int} (x : Tape) (h : ↑t-↑(stop e)≤p) :
    Rule30.run (board x n b e) t p=Rule30.run (station x n b) t p := by
  apply light_cone
  intro j l _
  exact if_neg (by omega)

theorem transparent (x : Tape) (l : t≤stop e) :
    detector.fires (Rule30.run (board x n b e) t) ↔
      bell.fires (Rule30.run (Terminal.board x n b 2) t) := by
  rw [←word]
  constructor <;> intro h j
  · rw [←front x (by change (t:Int)-↑(stop e)≤0+↑j.val;omega)]
    exact h j
  rw [front x (by change (t:Int)-↑(stop e)≤0+↑j.val;omega)]
  exact h j

theorem edge (h : Ready x n q b) (r : 4*e+8<q) (l : t<stop e) :
    HiddenTile.Strip (Ruler.frame (board x n b e) t) (-↑(stop e)) 2 (Cap.drive t) := by
  intro j d
  rw [Ruler.frame,front x (by omega)]
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · rw [show -↑(stop e)+↑(0:Nat)+(↑t:Int)=↑t-↑(stop e) by omega]
    exact (follows h r (by omega)).1
  rw [show -↑(stop e)+↑(1:Nat)+(↑t:Int)=↑t-↑(stop e)+1 by omega]
  exact (follows h r (by omega)).2

theorem lock (h : Ready x n q b) (r : 4*e+8<q) :
    Past (Rule30.run (board x n b e) (stop e)) 1 := by
  intro j l
  by_cases a : j=0
  · rw [a,front x (by omega),high h r];decide
  have p := realized (t:=0) (j:=0) (d:=stop e) (x:=board x n b e)
    (c:=Cap.drive) (y:=Cap.checker)
    (fun i l => if_pos (by omega)) (fun v l => by
      rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero,Int.zero_sub]
      exact edge h r l) j (by omega)
  rwa [Nat.zero_add] at p

theorem frozen (h : Ready x n q b) (r : 4*e+8<q) (l : stop e≤t) :
    Rule30.run (board x n b e) t 0=true := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le l
  have f : Bar (Rule30.run (board x n b e) (stop e)) 0 (-↑v) 0 :=
    fun j _ _ => lock h r j (by omega)
  rw [Rule30.run_add]
  simpa only [Nat.zero_add] using f.move (by decide) v 0 (by omega) (by omega)

theorem silent (h : Ready x n q b) (r : 4*e+8<q) (t : Nat) :
    ¬detector.fires (Rule30.run (board x n b e) t) := by
  intro a
  by_cases l : t≤stop e
  · have p := (transparent x l).mp a
    have k := byStop q e
    exact ((first h _).mpr rfl).2 t (by omega) p
  have z : Rule30.run (board x n b e) t 0=false := a ⟨0,by decide⟩
  exact Bool.noConfusion ((frozen h r (by omega)).symm.trans z)

theorem fires (h : Ready x n q b) (r : q≤4*e+8) :
    clock q≤stop e ∧ detector.fires (Rule30.run (board x n b e) (clock q)) ∧
    ∀s<clock q, ¬detector.fires (Rule30.run (board x n b e) s) := by
  have g := (byStop q e).mpr r
  have p := (first h _).mpr rfl
  exact ⟨g,(transparent x g).mpr p.1,
    fun s l a => p.2 s l ((transparent x (by omega)).mp a)⟩

theorem alarm (h : Ready x n q b) (e : Nat) :
    (∃ t, detector.fires (Rule30.run (board x n b e) t)) ↔ q≤4*e+8 := by
  constructor
  · rintro ⟨t,a⟩
    by_cases l : 4*e+8<q
    · exact False.elim (silent h l t a)
    omega
  exact fun r => ⟨_,(fires h r).2.1⟩

end Field.Pair.Prime.Capped

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
