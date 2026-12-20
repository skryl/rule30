import Rule30.HiddenFollowPhaseTapCheck
import Rule30.HiddenTileFirCore

/-!
The certified cell actually carries the outgoing bit. Setting only
that cell preserves the packet invariant with its new value. This
diagnostic applies to either value and every possible eastern tail.
-/
namespace Rule30.HiddenFollow.Phase.Tap
open HiddenTile HiddenTile.Relay
open Fir (view)
open TagRelay.Sixteen
open Packet (Has evolve)
open Ruler (frame)

def Core (x : Row) (j : Int) (d : Bool) :=
  ∃ s, Ending.Prefix (view x j) (room s) (edit (middle s) d) (mask s)

variable {x : Row} {j : Int} {s : State} {d : Bool}

theorem room_ok (s : State) : 519<room s := by cases s <;> decide

theorem plane (x : Row) (j : Int) (t : Nat) :
    frame (view x j) t=view (frame x t) j := by
  funext i
  rw [frame,Fir.view_run,view,view,frame,Int.add_assoc]

theorem Core.raw (h : Core x j d) : x (j+519)=d := by
  obtain ⟨s,h⟩ := h
  have e := h.fixed 519 (room_ok s)
  rw [edit,Cascade.change_bit,if_pos rfl,Int.zero_add] at e
  exact e.symm

theorem Core.write (h : Core x j d) (b : Bool) :
    Core (put x (j+519) b) j b := by
  obtain ⟨s,h⟩ := h
  have w := room_ok s
  refine ⟨s,⟨?_,?_⟩⟩
  · intro i l
    have g := h.fixed i l
    rw [edit,Cascade.change_bit] at g ⊢
    rw [view,put]
    by_cases k : i=519
    · rw [if_pos k,if_pos (by omega)]
    rw [if_neg k,if_neg (by omega)]
    rwa [if_neg k,view] at g
  have e : Ending.ending (view (put x (j+519) b) j) (room s)=
      Ending.ending (view x j) (room s) := by
    have z : (fun i : Nat => view (put x (j+519) b) j (↑(room s)+↑i))=
        (fun i : Nat => view x j (↑(room s)+↑i)) := by
      funext i
      rw [view,put,if_neg (by omega),view]
    exact Fin.ext (congrArg (fun f => Plan.Packed.pack f 6) z)
  rw [e]
  exact h.openEnd

theorem enter (h : s.On x j)
    (r : Strip x (j-↑(span true)) (span true) (body true s.phase)) :
    Core (frame x (start s+1)) (j-↑(span true)) (value s) := by
  let m := j-↑(span true)
  have f : Has (view x m) 0 (span true) (body true s.phase) := by
    intro i l
    rw [view,Int.zero_add]
    exact (r i l).symm
  have u : Has (view x m) (0+↑(span true)) s.width s.code := by
    intro i l
    rw [view,show m+(0+↑(span true)+↑i)=j+↑i by unfold m;omega]
    exact (h i l).symm
  have z := left s
  rw [before,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z
  have y := (Ending.begin (f.append u)).advance z.1.1
  have e := (Ending.begin y.1).step z.1.2
  rw [←Ruler.add,plane] at e
  refine ⟨s,⟨?_,e.openEnd⟩⟩
  intro i l
  rw [edit,Cascade.change_bit]
  split
  · subst i
    rw [←z.2.1]
    exact e.fixed _ l
  exact e.fixed _ l

theorem Core.exit (h : Core x j d) :
    (out d).On (frame x (delay d)) j ∧
    ∀ i<delay d, Border (frame x i) j (531+i) := by
  obtain ⟨s,h⟩ := h
  have e := right s d
  rw [after,Bool.and_eq_true] at e
  obtain ⟨g,u⟩ := h.advance e.2
  rw [plane] at g
  constructor
  · intro i l
    have y := g i l
    rw [Int.zero_add] at y
    exact y.symm
  intro i l
  refine ⟨evolve (edit (middle s) d) i,?_,cleared e.1 l⟩
  intro k v
  have b := u i l k v
  rw [plane] at b
  exact b

end Rule30.HiddenFollow.Phase.Tap
