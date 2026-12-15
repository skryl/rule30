import Rule30.HiddenTileFirst

/-!
The prefix delay is a physical quantity. At every packet boundary
the marked pulse returns to the same 13-site word. All unused data
slots have their literal initial contents again. The very first
change to the low ray's ordinary clock follows exactly nine ticks
later.
-/
namespace Rule30.HiddenTile.Balance
open Ruler (frame)
open Pace Pace.Piece

def crossing (u : List Bool) := 68+7140*u.length+170*u.count true

theorem duration_of (u : List Bool) : 68+ticks (payload u)=crossing u := by
  rw [payload,duration,(ten_size _).1,(ten_size _).2,crossing];omega

theorem beginPath (k : Nat) (u v : List Bool) :
    Installed (raw k (u++v)) (launch k (u++v).length)
      (payload u++(payload v++rest k)) := by
  have h := installed k (u++v)
  rw [pieces,line,part,payload_append,List.append_assoc,List.append_assoc] at h
  exact h

theorem rearm (k : Nat) (u v : List Bool) :
    let j := position k (u++v).length u.length
    let x := frame ((code k).row (u++v)) (crossing u)
    Strip x j 13 mark ∧
    Strip x (j-8280*↑v.length) (8280*v.length) (image 0 (payload v)) := by
  dsimp only
  rw [encoded]
  have h := (beginPath k u v).travel
  rw [duration_of,(spanOf u).1,show launch k (u++v).length-↑(8280*u.length)=
    position k (u++v).length u.length by unfold position;omega] at h
  constructor
  · intro i hi
    rw [upper _ _ _ _ (by unfold position launch;rw [List.length_append];omega)]
    exact h.word i hi
  have z := strip h.1
  rw [(spanOf v).1,show (↑(8280*v.length):Int)=8280*↑v.length by omega] at z
  intro i hi
  rw [upper _ _ _ _ (by unfold position launch;rw [List.length_append];omega)]
  exact z i hi

theorem starting (k : Nat) (u v : List Bool) :
    Installed (raw k (u++v)) (launch k (u++v).length) (payload u) := by
  have h := beginPath k u v
  exact ⟨cold (strip h.1),h.2⟩

theorem readClock {x : Row} {j : Int} {bs : List Piece} {t : Nat}
    (h : Installed x j bs) (ht : t≤68+ticks bs+9) :
    frame x t (j-↑(width bs))=
      if t=68+ticks bs+9 then false else lane false (t+offset bs) 0 := by
  by_cases early : t<68
  · rw [if_neg (by omega)]
    obtain ⟨c,w⟩ := h.approach t (by omega)
    obtain ⟨g,z⟩ := guard false ⟨t,by change t<68;omega⟩
    exact c.bottom (w.trim g z)
  have g := h.wake.read (t-68) (by omega)
  rw [←Ruler.add,show 68+(t-68)=t by omega] at g
  rw [g,lane,lane,clock,clock,show (t-68+offset bs)%17=(t+offset bs)%17 by omega]
  split <;> split <;> first | rfl | omega

theorem departure (k : Nat) (u v : List Bool) (t : Nat) (ht : t≤crossing u+9) :
    frame ((code k).row (u++v)) t (position k (u++v).length u.length)≠lane false t 0 ↔
      t=crossing u+9 := by
  have g := readClock (starting k u v) (t:=t) (by rw [duration_of];exact ht)
  rw [duration_of,(spanOf u).1,show launch k (u++v).length-↑(8280*u.length)=
    position k (u++v).length u.length by unfold position;omega] at g
  rw [encoded,upper _ _ _ _ (by unfold position launch;rw [List.length_append];omega),g]
  have a := (spanOf u).2
  by_cases z : t=crossing u+9
  · rw [if_pos z,lane,clock,show t%17=9 by unfold crossing at z;omega]
    exact iff_of_true (by decide) z
  rw [if_neg z,lane,lane,clock,clock,show (t+offset (payload u))%17=t%17 by omega]
  exact iff_of_false (fun p => p rfl) z

end Rule30.HiddenTile.Balance
