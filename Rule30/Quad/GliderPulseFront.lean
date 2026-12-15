import Rule30.Quad.GliderPulsePass

/-! Ordinary launches before the final probe. The lower receiver
cannot affect this first pulse or the bit which follows it. -/
namespace Rule30.Quad.Glider.Pulse
open Ruler Packet
open Branch (Block)
open Tally (program deck elapsed)
open Threshold (top seed time edge source prepared span machine pause idle)
open Fetch (Record Position)

variable {w : Block} {t u i : Nat} {r : Record}

theorem clear (g : t+1782≤time w.length) (e : t≤elapsed (program w) i)
    (v : -1757-↑t+11<source w.length-5048*↑i) : ¬signal (seed w) t := by
  intro f
  apply waiting (prepared w i t e) v
  intro k
  have z := Threshold.high w (t+k.val) (-1757-↑(t+k.val:Nat)) (by unfold edge;omega)
  rw [frame,frame,Int.sub_add_cancel] at z
  rw [←z]
  exact f k

theorem before (h : 84≤Tally.count (program w) w.length)
    (g : t+1782≤time w.length) : ¬signal (seed w) t := by
  let d := (time w.length-t-1760)/5048+1
  have b : d≤w.length := by unfold d time at *;omega
  have a := span (program w) (w.length-d) w.length (by omega)
  have := Tally.offset (program w) w.length
  apply clear (i:=w.length-d) g
  · unfold d time at *
    omega
  unfold d source time at *
  omega

theorem far (hi : i≤w.length)
    (a : source w.length-5048*↑i+↑(elapsed (program w) i)= -78)
    (g : t+15640≤elapsed (program w) i) : ¬signal (seed w) t := by
  let d := (elapsed (program w) i-t-1668)/5048+1
  have b : d≤i := by unfold d source at *;omega
  have h := span (program w) (i-d) i (by omega)
  apply clear (i:=i-d)
  · unfold time source at *;omega
  · unfold d at *;omega
  unfold d at *;omega

theorem incomingQuiet (h : Position w i r)
    (a : source w.length-5048*↑i+↑(elapsed (program w) i)= -78) :
    between (seed w) 0 (elapsed (program w) i) := by
  let p := program w
  let t := elapsed p (i-6)
  have lo := h.room.1
  have e : elapsed p i=t+1932*12 := by
    have z := Threshold.straight (p:=p) (i:=i-6) 6
      (by intro k l u;exact h.trail k l (by omega))
    rw [Nat.sub_add_cancel lo] at z
    exact z
  have f : ∀ k<12,deck (Tally.tail p (i-6)) k=idle := by
    intro k hk
    rw [deck,Tally.tail]
    change (if _ then (program w _).first else (program w _).second)=_
    rw [h.trail _ (by omega) (by omega)]
    split <;> rfl
  have d : deck (Tally.tail p (i-6)) 12=.probe r.a r.b := by
    change (program w (i-6+6)).first=_
    rw [Nat.sub_add_cancel lo,h.head]
    rfl
  have u := train ((machine w).run (i-6)).ready f d (by
    change elapsed (program w) i=t+1932*12 at e
    unfold t p at e
    omega)
  intro s _ g
  have hi := h.room.2
  by_cases late : s+15640≤elapsed (program w) i
  · exact far (by omega) a late
  intro z
  change elapsed (program w) i=t+1932*12 at e
  apply u s (by change t≤s;omega) (by change s<t+1932*12;omega)
  intro k
  have b := Threshold.high w (s+k.val) (-1757-↑(s+k.val:Nat))
    (by unfold edge time source at *;omega)
  rw [frame,frame,Int.sub_add_cancel] at b
  rw [←b]
  exact z k

theorem aligned (h : Position w i r) (c : r.c=true) (d : r.d=true)
    (a : source w.length-5048*↑i+↑(elapsed (program w) i)= -78) :
    first (seed w) (elapsed (program w) i+offset r.control) r.control := by
  have a0 : deck (Tally.tail (program w) i) 0=.probe r.a r.b := by
    change (program w (i+0)).first=_
    rw [Nat.add_zero,h.head];rfl
  have a1 : deck (Tally.tail (program w) i) 1=.gain := by
    change (program w (i+0)).second=_
    rw [Nat.add_zero,h.head];rfl
  have a2 : deck (Tally.tail (program w) i) 2=probe := by
    change (program w (i+1)).first=_
    rw [h.next,c,d];rfl
  obtain ⟨g,f⟩ := pass ((machine w).run i).ready a0 a1 a2 a
  have topBit (k : Nat) (e : k≤elapsed (program w) i+offset r.control+12) :
      run (seed w) k (-1757)=run (top w) k (-1757) := by
    have hi := h.room.2
    have b : offset r.control≤5685 := by unfold offset;split <;> decide
    have z := Threshold.high w k (-1757-↑k) (by unfold edge time source at *;omega)
    rwa [frame,frame,Int.sub_add_cancel] at z
  refine ⟨⟨?_,?_⟩,(incomingQuiet h a).join ?_⟩
  · intro k
    rw [topBit _ (by omega)]
    exact g.1 k
  · rw [topBit _ (by omega)]
    exact g.2
  intro s lo hi z
  apply f s lo hi
  intro k
  rw [←topBit _ (by omega)]
  exact z k

end Rule30.Quad.Glider.Pulse
