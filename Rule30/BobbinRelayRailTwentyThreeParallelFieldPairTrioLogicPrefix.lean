import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicPhysical

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The induction invariant permits any fixed prefix. Adding a tile
extends the prefix by its exact physical width and preserves the
suffix. This makes one-pin edits local even inside longer programs.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

structure Prefix (w : Tape → Tape) (n : Nat) : Prop where
  endAt : ∀s,drop (w s) n=s
  same : ∀s t i,i<n → w s i=w t i

theorem Prefix.thenDo (p : Prefix w n) (q : Prefix y m) :
    Prefix (fun s => w (y s)) (n+m) := by
  constructor
  · intro s
    rw [Rec.split,p.endAt,q.endAt]
  intro s t j h
  by_cases l : j<n
  · exact p.same _ _ _ l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n≤j)
  change drop (w (y s)) n j=drop (w (y t)) n j
  rw [p.endAt,p.endAt]
  exact q.same _ _ _ (by omega)

theorem fixed (s : Tape) (m : Nat) : Prefix (Rec.concat s m) m :=
  ⟨fun _ => Rec.tail _ _ _,fun _ _ _ l => (if_pos l).trans (if_pos l).symm⟩

theorem tiled (tile : Tile) : Prefix tile.place tile.span := by
  cases tile with
  | a => exact fixed (Field.raw false).testBit 14
  | b => exact fixed (Field.raw true).testBit 20
  | pin q => exact fixed (Write.code (!q)).testBit 34

theorem append (u : List Tile) : Prefix (assemble u) (span u) := by
  induction u with
  | nil =>
    constructor
    · intro s;funext i;rw [drop,span,Nat.zero_add];rfl
    · intro _ _ i l;exact (Nat.not_lt_zero _ l).elim
  | cons el u ih => exact (tiled el).thenDo ih

theorem boot : Prefix init 72 := by
  exact (fixed (Field.head false).testBit 16).thenDo (append [.a,.a,.a,.a])

theorem switch (p : Prefix w n) (e : 2≤n) (neg value alt : Bool) (s : Tape) :
    steps (w (assemble (gate neg value) s)) 8=
    RingScan.replace (steps (w (assemble (gate neg alt) s)) 8) (n+17) value := by
  exact one (s:=assemble (suffix neg) s) (b:=alt) (d:=value) e
    (p.endAt (assemble (gate neg alt) s)) (p.same _ _)
    (p.endAt (assemble (gate neg value) s))

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
