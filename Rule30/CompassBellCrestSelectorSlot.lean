import Rule30.CompassBellCrestSelectorDormant

namespace Rule30.HiddenTile.Selector
open Pace (Cold width offset)
open Balance (strip image)

theorem lineAppend (u v : List Bool) : line (u++v)=line u++line v := by
  induction u with
  | nil => rfl
  | cons b u ih => simp only [line,List.cons_append,ih,List.append_assoc]

def start (v : List Bool) := (30:Int)+↑(510*v.length)
def block (i : Nat) (c : Bool) := image (phase i) (slot c)

theorem rest (a b : Bool) (u v : List Bool) :
    Cold (board true a b (u++v)) (start v) (phase u.length) (line v) := by
  have z := (installed a b (u++v)).2.1
  rw [lineAppend] at z
  have f := z.endOf
  rw [widthLine,show top 0 (u++v).length-↑(510*u.length)=start v by
    unfold top start;rw [List.length_append];omega] at f
  exact f.phase_eq (by rw [Nat.zero_add];exact offsetLine u)

theorem packet (a b : Bool) (u v : List Bool) (c : Bool) :
    Strip (board true a b (u++c::v)) (start v) 510 (block u.length c) := by
  have g := rest a b u (c::v)
  rw [line] at g
  have z := strip g
  rw [(sizes c).1,show start (c::v)-↑(510:Nat)=start v by
    unfold start;rw [List.length_cons];omega] at z
  exact z

theorem bottom (a b : Bool) (u v : List Bool) :
    Strip (board true a b (u++v)) 30 (510*v.length) (image (phase u.length) (line v)) := by
  have z := rest a b u v
  have h := strip (r:=[]) (by rw [List.append_nil];exact z :
    Cold (board true a b (u++v)) (start v) (phase u.length) (line v++[]))
  rw [widthLine,show start v-↑(510*v.length)=30 by unfold start;omega] at h
  exact h

theorem outside (a b : Bool) (u v : List Bool) (c d : Bool) (i : Int)
    (e : ¬(start v≤i ∧ i<start v+510)) :
    board true a b (u++c::v) i=board true a b (u++d::v) i := by
  have f : (u++c::v).length=(u++d::v).length := by simp
  by_cases l : i<30
  · rw [encoded,encoded,raw,raw,f,if_pos l,if_pos l]
  by_cases r : i<start v
  · have g (x : Bool) : board true a b (u++x::v) i=
        (image (phase (u.length+1)) (line v)).testBit (i-30).toNat := by
      have z := bottom a b (u++[x]) v (i-30).toNat (by unfold start at r;omega)
      simpa only [List.append_assoc,List.singleton_append,List.length_append,
        show [x].length=1 from rfl,show (30:Int)+↑(i-30).toNat=i by omega] using z
    rw [g,g]
  by_cases q : i<top 0 (u++c::v).length
  · have g (x : Bool) : board true a b (u++x::v) i=
        (image 0 (line u)).testBit (i-(start v+510)).toNat := by
      have z := (installed a b (u++x::v)).2.1
      rw [lineAppend] at z
      have y := strip z
      rw [widthLine,show top 0 (u++x::v).length-↑(510*u.length)=start v+510 by
        unfold top start;rw [List.length_append,List.length_cons];omega] at y
      have t := y (i-(start v+510)).toNat (by
        unfold top at q;unfold start at *;rw [List.length_append,List.length_cons] at q;omega)
      rwa [show start v+510+↑(i-(start v+510)).toNat=i by omega] at t
    rw [g,g]
  rw [encoded,encoded,raw,raw,if_neg q,←f,if_neg q]

end Rule30.HiddenTile.Selector
