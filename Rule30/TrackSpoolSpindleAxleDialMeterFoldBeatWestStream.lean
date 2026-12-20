import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestTables

/-!
Allow the known right edge of a moving command register to advance.
Each newly determined ray comes from a high predecessor, without
fixing an eastern padding or constraining the incoming data.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Rule30.Transit.West
open Carrier (ray)
open Commands (Op)
open Packet (Has)
set_option maxRecDepth 5800
set_option maxHeartbeats 2900000

def send (p : Block) (q : Op) : Block :=
  let z := Plan.Packed.join 1 2 (pulse q) p.2
  (p.1+(z.testBit (p.1+1)).toNat,Plan.Packed.update 1 z)

def Streaming (x : Row) (u : List Op) (t : Nat) (p : Block) :=
  Wide x u t p.1 p.2

variable {x : Row} {t : Nat} {q : Op} {u v : List Op} {p : Block}

theorem through (h : Has x (-1) 2 (pulse q)) (a : Has x 1 p.1 p.2) :
    Has (ray x 1) 1 (send p q).1 (send p q).2 := by
  let z := Plan.Packed.join 1 2 (pulse q) p.2
  have f : Has x (-1) (2+p.1) z := h.append a
  intro k hk
  dsimp only [send] at hk ⊢
  change k<p.1+(z.testBit (p.1+1)).toNat at hk
  have u : k≤p.1 := by
    have r : (z.testBit (p.1+1)).toNat≤1 := by cases z.testBit (p.1+1)<;>decide
    omega
  have g := Plan.Packed.update_bit (L:=1) (j:=0) (i:=k) z
  simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] at g
  rw [g,f k (by omega),f (k+1) (by omega),Carrier.advance,
    show ray x 0=x by funext i;simp [ray,Rule30.run],
    show (1:Int)+↑k-2= -1+↑k by omega,show (1:Int)+↑k-1= -1+↑(k+1:Nat) by omega]
  by_cases l : k<p.1
  · rw [f (k+2) (by omega),show (1:Int)+↑k= -1+↑(k+2:Nat) by omega]
  have aa : z.testBit (p.1+1)=true := by
    cases e : z.testBit (p.1+1)
    · rw [e] at hk; simp at hk;omega
    rfl
  rw [f _ (by omega)] at aa
  rw [show k=p.1 by omega,aa]
  simp [localRule]

theorem Streaming.next (h : Streaming x (q::u) t p) :
    Streaming (ray x 1) u (t+1) (send p q) := by
  exact ⟨(Wide.next h).left,through h.command h.data⟩

theorem Streaming.execute (h : Streaming x (u++v) t p) :
    Streaming (ray x u.length) v (t+u.length) (u.foldl send p) := by
  induction u generalizing x t p with
  | nil => rwa [List.length_nil,Nat.add_zero,List.foldl_nil,
      show ray x 0=x by funext j;simp [ray,Rule30.run]]
  | cons q u ih =>
    rw [List.cons_append] at h
    rw [List.foldl_cons,List.length_cons,show u.length+1=1+u.length by omega,Carrier.add,
      show t+(1+u.length)=t+1+u.length by omega]
    exact ih h.next

def fringe (p : Block) := (p.1-14,p.2 >>> 14)

theorem Streaming.raw (h : Streaming x u t p) : Known x (fringe p) := by
  intro i l
  dsimp only [fringe] at l ⊢
  rw [Nat.testBit_shiftRight,h.data _ (by omega),show (1:Int)+↑(14+i:Nat)=15+↑i by omega]

theorem streamIn {b : Bool} (h : Gates.Ready x u t (Gates.acc b)) :
    Streaming x u t (15,Gates.acc b) := by
  refine ⟨h.left,?_⟩
  intro i l
  rw [Int.add_comm]
  exact (h.data _ l).symm

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
