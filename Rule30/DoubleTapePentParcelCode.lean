import Rule30.DoubleTapePentParcelMachine

/-!
A literal at index i in stage n arrives at pin i modulo twelve.
All coordinates and finite patch extents are independent of the
program and both register values.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel
open Rule30.Two
open Barrington.Uniform (Atom values)
open Reach.First
open Circuit (request)
set_option Elab.async false

variable {i n h : Nat} {v : Words}

theorem index (w : List Bool) (i : Nat) (l : i<w.length) :
    ((packs w)[i/12]?.getD [])[i%12]?=some w[i] := by
  rw [packs]
  split
  next e =>
    rw [Nat.div_eq_of_lt (show i<12 by omega),Nat.mod_eq_of_lt (show i<12 by omega)]
    exact List.getElem?_eq_getElem l
  next e =>
    by_cases z : i<12
    · rw [Nat.div_eq_of_lt z,Nat.mod_eq_of_lt z]
      change (w.take 12)[i]?=_
      rw [List.getElem?_eq_getElem (show i<(w.take 12).length by rw [List.length_take];omega),
        List.getElem_take]
    rw [show i/12=(i-12)/12+1 by omega,List.getElem?_cons_succ,
      show i%12=(i-12)%12 by omega,index (w.drop 12) (i-12) (by rw [List.length_drop];omega),
      List.getElem_drop]
    simp only [Nat.add_sub_of_le (show 12≤i by omega)]
termination_by w.length
decreasing_by rw [List.length_drop];omega

theorem locate (v : Words) (n : Nat) (l : i<(v n).length) :
    (payload v (count v n+i/12))[i%12]?=some (v n)[i] := by
  have a : count v n+i/12<count v (n+1) := by rw [count_next];omega
  have b : i/12<(packs (v n)).length := by rw [(shape _).2.1];omega
  have r := index _ _ l
  rw [List.getElem?_eq_getElem b] at r
  rw [stable v a]
  simp only [tape,count]
  simp only [List.getElem_append_right (Nat.le_add_right (tape v n).length (i/12)),
    Nat.add_sub_cancel_left]
  exact r

def launch (v : Words) (n i : Nat) := duration v n+8610*(i/12)+tick (i%12)

theorem stage_pin (v : Words) (s : State) (n : Nat) (l : i<(v n).length) :
    run (input v s) (launch v n i) (site (i%12))=(v n)[i] := by
  obtain ⟨u,z⟩ := List.getElem?_eq_some_iff.mp (locate v n l)
  have e := command v s u
  rw [partial_clock v n (by omega),clock] at e
  exact e.trans z

theorem finite_pin (v : Words) (s : State) (a : n<h) (l : i<(v n).length) :
    run (finite v h s) (launch v n i) (site (i%12))=(v n)[i] := by
  obtain ⟨u,z⟩ := List.getElem?_eq_some_iff.mp (locate v n l)
  have m : count v (n+1)≤count v h := mono v a
  rw [count_next] at m
  have e := finite_command v s (h:=show count v n+i/12<count v h by omega) u
  rw [partial_clock v n (by omega),clock] at e
  exact e.trans z

def encoder (v : List Bool → Atom → Bool) (b : Bool) (n : Nat) :=
  Flash.encoder (fun w => plan (source (v w))) (fun w => count (source (v w)) n)
    (fun _ => request b)

theorem physical (v : List Bool → Atom → Bool) (b : Bool) (n : Nat) (w : List Bool) :
    (encoder v b n).row w=finite (source (v w)) n (request b) :=
  Flash.physical _ _ _ _

theorem geometry (v : List Bool → Atom → Bool) (b : Bool) (n : Nat) (w : List Bool) :
    (encoder v b n).start w=Flash.cut (time n) ∧
    ((encoder v b n).data w).length=Flash.size (time n) := by
  simp only [encoder,Flash.encoder,List.length_ofFn,clock,time,
    independent (v w) (fun _ => false),and_self]

theorem finite_query (v : Words) (h : Nat) (j : Int) :
    finite v h (request false) j≠finite v h (request true) j ↔ j= -2 := Flash.single _ _ _

theorem coordinate (v : Atom → Bool) (n i : Nat) :
    launch (source v) n i=time n+8610*(i/12)+533+39*(i%12) := by
  rw [launch,independent v (fun _ => false),time,tick];omega

theorem literal (v : Atom → Bool) (b : Bool) (n : Nat) (l : i<(Global.stage n .b).length) :
    run (input (source v) (request b)) (time n+8610*(i/12)+533+39*(i%12)) (site (i%12))=
      Barrington.read v (Global.stage n .b)[i] := by
  have a := stage_pin (source v) (request b) n (i:=i) (by rw [source,List.length_map];exact l)
  rw [coordinate] at a
  simpa only [source,List.getElem_map] using a

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Parcel
