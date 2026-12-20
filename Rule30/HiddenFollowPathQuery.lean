import Rule30.HiddenFollowPathInstall
import Rule30.HiddenFollowPairAlarm

/-!
For arbitrary streams, the first simultaneous request determines
the record. The computed dot product inside that record selects a
second address. The retrieved bit is physically live. Neither stage
requires the date or position of a read to be supplied during the run.
-/
namespace Rule30.HiddenFollow.Phase.Path
open HiddenTile
open HiddenTile.Relay (put)
open HiddenTile.Fir (view)
open Grid.Revisit.PhaseCounter.Delay.Scan (Mark)
open Ruler (frame)
open Bridge (Arrival)
open Pair (Bits Initial)
open Tally (mark)

variable {x : Row} {j i : Int} {s : State} {v : List Bool} {d : Bool}
variable {m k p t r : Nat} {f g : Bits}

theorem control (a : Arrival x j p s t) (c : Cold x j p (v++[true]))
    (date : t+elapsed s v+mark (finish s v)=r)
    (site : j-↑(distance v)-675+↑r=i) :
    Tap.Core (run x r) (i-519) (Tap.value (finish s v)) := by
  have e := a.go (take c)
  have z := (c.skip.wait e.1).rephase e.2.2
  obtain ⟨w,y⟩ := Tap.enter e.2.1 z.1
  unfold mark at date
  rw [←Ruler.add,date,show view (frame x r) (j-↑(distance v)-↑(span true))=
      view (run x r) (i-519) by
        funext q
        rw [view,frame,view,show span true=1194 by rfl]
        congr 1
        omega] at y
  exact ⟨w,y⟩

theorem consume (a : Tap.Core x (-766) d) :
    run x 383 (-383)=(!d) := by
  obtain ⟨w,h⟩ := a.exit
  cases d
  · obtain ⟨q,u,l⟩ := h 383 (by decide)
    have r := u 0 (by decide)
    rw [frame,show (-766:Int)+↑(0:Nat)+↑(383:Nat)= -383 by decide] at r
    rw [r,Nat.testBit_zero]
    rw [eff,show pair (531+383)=3 by decide] at l
    have v : q%2=1 := by
      by_cases e : q%2=0
      · rw [e,Nat.mul_zero,Nat.or_zero] at l
        omega
      omega
    rw [v]
    decide
  have r := w 0 (by decide)
  rw [frame,show Tap.delay true=383 by rfl,
    show (-766:Int)+↑(0:Nat)+↑(383:Nat)= -383 by decide] at r
  rw [r]
  decide

theorem arranged (b : Rows m) (a : Arrival x 0 22 State.low (744+340*slot m k))
    (c : Cold x 0 22 (program b (k+1))) :
    let t := date b k
    let d := (b k).answer
    Report x (-247) t d ∧ run x (t+383) (-383)=(!d) ∧
    ∀u,run (put (run x t) (-247) u) 383 (-383)=(!u) := by
  obtain ⟨v,w,e,l,q,z⟩ := chosen b k
  rw [e,show true::w=[true]++w by rfl,←List.append_assoc] at c
  have j : (0:Int)-↑(distance v)-675+↑(date b k) = -247 := by omega
  have r := station a (take c) q j (by decide)
  have y := control a (take c) q j
  rw [z] at r y
  dsimp only
  refine ⟨r,?_,fun u => ?_⟩
  · rw [run_add]
    exact consume y
  exact consume (y.write u)

theorem result (b : Rows m) (h : Initial f g k) :
    let x := machine b f g
    let t := date b k
    let d := (b k).answer
    Report x (-247) t d ∧ run x (t+383) (-383)=(!d) ∧
    ∀u,run (put (run x t) (-247) u) 383 (-383)=(!u) :=
  arranged b (release b h) (tape b f g _)

theorem absent (b : Rows m) (h : ∀i,(f i && g i)=false) (t : Nat) (d : Bool) :
    ¬Mark (run (machine b f g) t) (-247) d := by
  have g := (tape b f g (247+t)).wait (t:=t) (fun i _ => idle b h i)
  intro r
  apply dark (i:=-247-↑t) g (by omega) (by
    rw [(balanced _ _).1]
    have := Nat.le_mul_of_pos_right (247+t) (show 0<width m by unfold width;omega)
    omega) d
  intro i l
  rw [frame,show (-247:Int)-↑t+↑i+↑t= -247+↑i by omega]
  exact r i l

theorem signal (b : Rows m) (f g : Bits) :
    (∃t d,Mark (run (machine b f g) t) (-247) d) ↔ ∃i,(f i && g i)=true := by
  constructor
  · rintro ⟨t,d,r⟩
    apply Classical.byContradiction
    intro h
    exact absent b (fun i => Bool.eq_false_iff.mpr (fun e => h ⟨i,e⟩)) t d r
  rintro ⟨k,e⟩
  obtain ⟨i,a⟩ := Pair.least e
  exact ⟨date b i,(b i).answer,((result b a).1.2.1 _).mpr rfl⟩

end Rule30.HiddenFollow.Phase.Path
