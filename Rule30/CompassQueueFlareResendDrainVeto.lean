import Rule30.CompassQueueFlareResendDrainEmpty

/-! Both writer and pending cell affect the reread. The reread
affects the empty launch. Each comparison changes one cell. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Drain

open Fast (Clock Top)
open Center.Reverse (word short tail crop)
open Center (word_bit)
open Port (Rest doubleLow)
open Ruler (frame)
set_option Elab.async false
variable {x : Row} {a : Int} {n i j k t u : Nat}

open Pulse (Word)
open Focus.Path (state)
open CTS (halted)
open Binary (age parse Move)

def cut (n t e : Nat) := Copy.flip (run (board n false) t) (site n+↑e)
def edited (n t e : Nat) : Row := fun s => cut n t e (s+↑t)

variable (n : Nat)

theorem changed {r : Nat} (h : (clock n false).tap j+↑t=site n+↑r) :
    Rightmost (edited n t r) ((clock n false).row t) ((clock n false).tap j) := by
  constructor
  · rw [edited,physical,cut,Copy.flip,if_pos h]
    exact fun a => (Bool.not_eq_self _).mp a
  intro i l
  rw [edited,physical,cut,Copy.flip,if_neg (by omega)]

theorem generatedCut (k : Nat) (w : Word) :
    ¬parse (clock n false) 3 (edited n 33 52) k (false::w)=true := by
  have z : (clock n false).E+33=Binary.age 3 [false] := rfl
  exact Binary.noHead z (changed n (by rw [show 3+1=4 from rfl,tap4];omega)) k w

theorem exhaustionCut (k : Nat) :
    ¬parse (clock n false) 3 (edited n 57 74) k []=true := by
  have z : (clock n false).E+57=Binary.age 4 [] := rfl
  exact Binary.noEmpty z (changed n (by rw [show 4+1=5 from rfl,tap5];omega)) k

theorem controls :
    run (board n false) 57 (site n+74)=false ∧
    run (cut n 33 52) 24 (site n+74)=true := by
  refine ⟨(slots n false).2.2.2.2,?_⟩
  have g := Retry.Tag.changed (top n false) 33 19
  rw [show site n+↑(33:Nat)+↑(19:Nat)=site n+↑(52:Nat) by omega] at g
  have v := g.run 24 17
  rw [frame,show site n+↑(33:Nat)+↑(17:Nat)+↑(24:Nat)=site n+74 by omega] at v
  exact v.trans (by decide +kernel)

theorem stored :
    run (board n false) 33 (site n+52)=false ∧
    run (cut n 21 40) 12 (site n+52)=true := by
  refine ⟨(slots n false).2.2.2.1,?_⟩
  have g := Retry.Tag.changed (top n false) 21 19
  rw [show site n+↑(21:Nat)+↑(19:Nat)=site n+↑(40:Nat) by omega] at g
  have v := g.run 12 19
  rw [frame,show site n+↑(21:Nat)+↑(19:Nat)+↑(12:Nat)=site n+52 by omega] at v
  exact v.trans (by decide +kernel)


theorem writer :
    run (board n false) 33 (site n+52)=false ∧
    run (cut n 3 25) 30 (site n+52)=true ∧
    run (cut n 3 25) 18 (site n+40)=false := by
  refine ⟨(slots n false).2.2.2.1,?_⟩
  have g := Retry.Tag.changed (top n false) 3 22
  rw [show site n+↑(3:Nat)+↑(22:Nat)=site n+↑(25:Nat) by omega] at g
  have u := g.run 30 19
  have v := g.run 18 19
  rw [frame,show site n+↑(3:Nat)+↑(19:Nat)+↑(30:Nat)=site n+52 by omega] at u
  rw [frame,show site n+↑(3:Nat)+↑(19:Nat)+↑(18:Nat)=site n+40 by omega] at v
  exact ⟨u.trans (by decide +kernel),v.trans (by decide +kernel)⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Resend.Drain
