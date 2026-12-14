import Rule30.QuickLibrarySealWindow

/-!
Two literal inputs at 13 and 15 control the long return. The short
write is the same in all four cases. At the boundary the two controls
and every higher ray are restored as well. The four lower cells are
free and no lower continuations are needed for these conclusions.
-/
namespace Rule30.Quick.Seven.Library.Seal.Card
open Braid Plan.Packed

def enable (i j : Bool) := (!i) && j

def apply (i j : Bool) (a : Bits) := if enable i j then flip a else a

def fourth (i j : Bool) (a : Bits) (d : Bool) :=
  d ^^ (enable i j && ((!a.1) || (a.2.1 == a.2.2)))

def abc (z u : Nat) : Bits := (bit 64 z 3 u,bit 64 z 2 u,bit 64 z 1 u)

def bcd (z u : Nat) : Bits := (bit 64 z 2 u,bit 64 z 1 u,bit 64 z 0 u)

variable {x : Row} {i j : Bool} {z u : Nat}

theorem Track.abcRead (a : Track x z u) : abc z u=read x 0 :=
  Prod.ext (a 3 (by decide)) (Prod.ext (a 2 (by decide)) (a 1 (by decide)))

theorem Track.bcdRead (a : Track x z u) : bcd z u=read x (-1) :=
  Prod.ext (a 2 (by decide)) (Prod.ext (a 1 (by decide)) (a 0 (by decide)))

private theorem last (i j : Bool) (a : Bits) (d : Bool) :
    let u := index i j a d
    abc finish u=apply i j a ∧ bit 64 finish 0 u=fourth i j a d ∧
    (abc flipped u).1=(!(apply i j a).1) := by
  rcases a with ⟨a,b,c⟩; decide +revert +kernel

set_option maxHeartbeats 1000000 in
private theorem upper_bits (i j : Bool) (a : Bits) (d : Bool) (k : Fin 16) :
    bit 64 finish (4+k.val) (index i j a d)=right i j (1+↑k.val) := by
  rcases a with ⟨a,b,c⟩; cases i <;> decide +revert +kernel

private theorem complete (g : Ready x i j) : Track (moving x 4608) finish (lane x i j) := by
  rw [←end_check]; exact g.sample _

theorem Ready.returns (g : Ready x i j) : Ready (moving x 4608) i j := by
  intro k hk
  by_cases e : k≤16
  · have h := upper_bits i j (read x 0) (raw x) ⟨(k-1).toNat,by omega⟩
    dsimp only at h
    have b := complete g (4+(k-1).toNat) (by omega)
    rw [show (↑(4+(k-1).toNat):Int)-3=k by omega] at b
    rw [show 1+(↑(k-1).toNat:Int)=k by omega] at h
    exact b.symm.trans h
  rw [Seal.above g.above _ _ (by omega),diagram,show 4608=72*64+0 by decide,Seal.period,
    right,if_neg e]
  rfl

theorem Ready.commit (g : Ready x i j) :
    read (moving x 4608) 0=apply i j (read x 0) ∧
    raw (moving x 4608)=fourth i j (read x 0) (raw x) := by
  have a := last i j (read x 0) (raw x)
  exact ⟨(complete g).abcRead.symm.trans a.1, (complete g 0 (by decide)).symm.trans a.2.1⟩

private theorem cell0 {x : Row} {v : Bits} (e : read x 0=v) : x 0=v.1 := congrArg Prod.fst e

/-- In a comparison copy the single cell holding the computed enable
at tick 95 is changed. This reverses the next address. -/
theorem Ready.reverse (g : Ready x i j) :
    moving (edit (moving x 95) 1) 4513 0=(!moving x 4608 0) := by
  have h : Tail (edit (moving x 95) 1) := by
    intro k hk
    rw [edit,edit,if_neg (by omega),if_neg (by omega),g.period.all 95 _ hk]
  have u := lane_lt x i j
  have e := ((g.sample 95).change u).all u h 4513
  rw [edit_check] at e
  have a := cell0 e.abcRead.symm
  have b := (last i j (read x 0) (raw x)).2.2
  have c := cell0 g.commit.1
  exact (a.trans b).trans (congrArg Bool.not c.symm)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
private theorem stages (i j : Bool) (a : Bits) (d : Bool) :
    let u := index i j a d
    let q := enable i j
    abc (go seed 6) u=flip a ∧
    (abc (go seed 9) u).2.2=(!(branch (flip a)).2.2) ∧
    (abc (go seed 12) u).2.2=((mix (flip a)).2.2 ^^ i) ∧
    bit 64 (go seed 12) 5 u=q ∧
    (abc (go seed 14) u).2.1=((flip a).2.1 ^^ q) ∧
    (abc (go seed 28) u).1=(apply i j a).1 ∧
    bit 64 (go seed 95) 4 u=q := by
  rcases a with ⟨a,b,c⟩; cases i <;> decide +revert +kernel

theorem Ready.issue (g : Ready x i j) :
    let a := read x 0
    let v := read (moving x 6) 0
    let q := enable i j
    v=flip a ∧
    moving x 9 (-2)=(!(branch v).2.2) ∧
    moving x 12 (-2)=((mix v).2.2 ^^ i) ∧
    moving x 12 2=q ∧
    moving x 14 (-1)=(v.2.1 ^^ q) ∧
    moving x 28 0=moving x 4608 0 ∧
    moving x 95 1=q := by
  have b := stages i j (read x 0) (raw x)
  change abc (go seed 6) (lane x i j)=_ ∧ _ at b
  obtain ⟨a,c,d,e,f,r,z⟩ := b
  have w := (g.sample 6).abcRead.symm.trans a
  dsimp only
  rw [w]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · exact ((g.sample 9) 1 (by decide)).symm.trans c
  · exact ((g.sample 12) 1 (by decide)).symm.trans d
  · exact ((g.sample 12) 5 (by decide)).symm.trans e
  · exact ((g.sample 14) 2 (by decide)).symm.trans f
  · exact (((g.sample 28) 3 (by decide)).symm.trans r).trans (cell0 g.commit.1).symm
  exact ((g.sample 95) 4 (by decide)).symm.trans z

theorem initial_ready (i j : Bool) (a : Bits) (d : Bool) : Ready (initial i j a d) i j :=
  putUpper _ _ _ _

theorem initial_literal (i j : Bool) (a : Bits) (d : Bool) :
    read (initial i j a d) 0=a ∧ raw (initial i j a d)=d :=
  ⟨putRead _ _ _ _,rfl⟩

end Rule30.Quick.Seven.Library.Seal.Card
