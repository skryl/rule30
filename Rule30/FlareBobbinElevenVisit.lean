import Rule30.FlareBobbinEleven

/-! The first pop generates residue 3. The next pop consumes it. Read cells are physically in the moving frame. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two.Eleven

open ForwardLoom.Bobbin.Fifo (Digit Tape scan turns drains)
open Pulse (Word)
set_option Elab.async false
variable {s : Memory} {n t i : Nat}

open ForwardLoom.Bobbin (source)
open Port (Rest firstPulse)
open Resend (opened)
open Resend.Train (packet)
open Resend.Rise (Chain sealedAt Neutral)
open Ruler (frame)
open Fast (Clock Top)
variable {k j : Nat}

def motor (n : Nat) := clock n 1 11

theorem sourceTimes :
    let w := ForwardLoom.Bobbin.Fifo.load [false]
    (∀ i : Fin 12, HiddenTile.Ivy.Fifo.line ForwardLoom.Bobbin.source w i.val≠[]) ∧
    HiddenTile.Ivy.Fifo.line ForwardLoom.Bobbin.source w 12=[] ∧
    ForwardLoom.Bobbin.Fifo.read w 2=after (init 1 11) 1 ∧
    ForwardLoom.Bobbin.Fifo.read w 9=after (init 1 11) 2 := by
  decide +kernel

variable (n : Nat)

theorem visit :
    Visit (motor n) 0 ∧ Visit (motor n) 129 ∧ Visit (motor n) 265 ∧
    parse (motor n) ((motor n).row 129) 1 ⟨1,[3]⟩=true ∧
    parse (motor n) ((motor n).row 265) 2 ⟨2,[]⟩=true ∧
    ¬EmptyPair (motor n) ((motor n).row 129) 1 ∧
    EmptyPair (motor n) ((motor n).row 265) 2 ∧
    ¬∃ d,Move (motor n) ((motor n).row 265) d := by
  have e : (motor n).E=age 0 (init 1 11) := rfl
  have a : Visit (motor n) 129 :=
    .later (u:=0) (d:=129) .initial (((moves e 0).2 129).mpr ⟨by decide,by decide,rfl⟩)
  have g : Visit (motor n) 265 :=
    .later (u:=129) (d:=136) a (((moves e 1).2 136).mpr ⟨by decide,by decide,rfl⟩)
  refine ⟨.initial,a,g,((moves e 1).1 1 _).mpr ⟨rfl,rfl⟩,
    ((moves e 2).1 2 _).mpr ⟨rfl,rfl⟩,?_,?_,?_⟩
  · exact fun p => (show (after (init 1 11) 1).ones≠[] by decide)
      ((emptyAt (reached e 1).1).mp p)
  · exact (emptyAt (reached e 2).1).mpr rfl
  exact fun p => (transition (reached e 2)).1.mp p rfl


theorem tap7 : (motor n).tap 7=site n+50 :=
  (motor n).locate ((top n 1 11).higher 50) 7 (by
    rw [show (motor n).P=1 from rfl];decide +kernel)

theorem slots :
    run (board n 1 11) 129 (site n+179)=false ∧
    run (board n 1 11) 265 (site n+315)=true := by
  have v := (top n 1 11).run 129 50
  have w := (top n 1 11).run 265 50
  rw [frame,show site n+↑(50:Nat)+↑(129:Nat)=site n+179 by omega] at v
  rw [frame,show site n+↑(50:Nat)+↑(265:Nat)=site n+315 by omega] at w
  rw [v,w]
  decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin.Two.Eleven
