import Rule30.CopperLyreTile

/-! Every later crossed rail loses the 0110 on a copy with one inner bit flipped. -/
namespace Rule30.Copper.Lyre
open Rotor.Front.Pair.Compass
open Queue.Flare
open Queue.Flare.Drift
open Queue.Flare.Drift.Meet
open Rule30.Quick.Stop.Free.Port.Cadence
open Mill (trace First double splice slide slideRun slideWord)
open Mill.Socket (bare clock Quiet Hit)
open Center.Reverse (word)
set_option Elab.async false

variable {x : Row} {p q i r k t : Nat}

/-- A diagnostic, on a copy. One flipped inner bit, no repeated clamps. -/
theorem shield (s : Sent x p) (l : 0<i) (e : p=q+i) {z : Int}
    (b : z<6+Meet.offset q i) (g : 0<t) :
    run (changedRow x q i) t z=run bare (trial i+t) z := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 1≤t by omega)
  have c := (Cut.lock (s.meets l e)).keep (by decide) u
  have a := c.1 (z-Meet.offset q i) (by omega)
  rw [show Cut.delay true=1 by decide,show Cut.phaseAt true=2 by decide,
    ←run_add,←near,slideRun,slide,Int.sub_add_cancel] at a
  rw [a,Mill.Socket.orbit]
  exact same (by unfold Meet.offset trial;omega)

def laterTile (x : Row) (q i r k : Nat) :=
  word (run (changedRow x q i) (trial k-trial i)) (point r k-1) 4

theorem stopped (s : Sent x p) (l : 0<i) (e : p=q+i)
    (h : p=r+k) (a : i<k) : laterTile x q i r k=12 := by
  apply Cut.packedWord (z:=12)
  intro j g
  rw [shield s l e (by unfold point Meet.offset;omega) (by unfold trial;omega),
    Nat.add_sub_of_le (by unfold trial;omega : trial i≤trial k),
    ←Center.word_bit (run bare (trial k)) (point r k-1) g]
  exact congrArg (fun v : Nat => v.testBit j) (idle r k).symm

theorem chain (s : Sent x p) (l : 0<i) (e : p=q+i) :
    tile x q i=6 ∧ pointValue x q i=true ∧
    (∀j<i,tile x q j=12) ∧
    (∀k, i<k → k≤p → tile x (p-k) k=6 ∧ laterTile x q i (p-k) k=12) ∧
    First (double (trace x 2)) (endTime p) ∧ Quiet (after x q i) :=
  ⟨generated s l e,s.high l e,fun j b => prior s (by omega),
   fun k b c => ⟨generated s (by omega) (by omega),stopped s l e (by omega) b⟩,
   s.arrives.first,s.veto l e⟩

end Rule30.Copper.Lyre
