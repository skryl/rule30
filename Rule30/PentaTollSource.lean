import Rule30.PentaTollAction

/-! On a periodic Chime table, the returning packet equals the
current source pair or empty status on every pass. Program length
does not determine a last probe. -/
namespace Rule30.Penta.Toll.Source
open Rule30.Two.Feedback hiding period
open Rule30.Penta.Splice.Chime (Source)
open Rule30.Penta.Splice.Signal (live bit update clear hit)
open Rule30.HiddenTile.Holly.Home (period)
open Gate (phase)
set_option Elab.async false
variable {u : Source} {d : Bool} {i : Nat}

def program (u : Source) : Toll.Program := fun i => Gate.slot (update u i) (bit u i)
def state (u : Source) (d : Bool) (i : Nat) := phase (live u d i)
def initial (d : Bool) := phase (some d)
def board (u : Source) (d : Bool) := row (program u) (initial d)
def input (w : List Bool) := initial (w.headD false)
def encoding (u : Source) := code (program u) 0 u.r (initial false) input

theorem runs (u : Source) (d : Bool) : Runs (program u) 0 (state u d) := by
  intro k
  rw [Nat.zero_add]
  exact Gate.carries (update u k) (bit u k) (live u d k)

theorem periodic (u : Source) : Repeats (program u) 0 u.r := by
  refine ⟨u.loop.1,?_⟩
  intro k l
  have e : update u (k+u.r)=update u k := by
    funext s;cases s <;> simp only [update,Splice.Signal.mode,u.loop.2 k l]
  rw [program,program,e,bit,bit,u.loop.2 k l]

theorem built (u : Source) (d : Bool) : (encoding u).row [d]=board u d :=
  (periodic u).built (runs u false) input [d]

theorem pin (u : Source) (d : Bool) (j : Int) :
    board u d j=if j=7 then d else board u false j := by
  by_cases e : j=7
  · subst j;cases d <;> rfl
  rw [if_neg e]
  by_cases g : 0≤j ∧ j<7
  · have a : ∀d : Bool,∀k : Fin 7,(Five.packet (initial d)).testBit k.val=
        (Five.packet (initial false)).testBit k.val := by decide +kernel
    simp only [board,row,if_neg (by omega : ¬j<0),if_pos (by omega : j<8)]
    exact a d ⟨j.toNat,by omega⟩
  by_cases l : j<0
  · rw [board,board,row,row,if_pos l,if_pos l]
  rw [board,board,row,row,if_neg l,if_neg l,if_neg (by omega),if_neg (by omega)]

theorem start (u : Source) (d : Bool) : Ready (board u d) (program u) 0 (state u d 0) :=
  seed _ _

theorem atTurn (u : Source) (d : Bool) (i : Nat) :
    Ready (run (board u d) (period*i)) (program u) i (state u d i) := by
  have q := (start u d).after (runs u d) i
  rwa [Nat.zero_add] at q

theorem read (h : u.Clear d i) :
    let x := board u d
    let t := period*i
    run x t 7=u.tape.stateAt d i ∧ run x (t+1) 6=(!u.tape.stateAt d i) ∧
    run x (t+130) (-61)=bit u i ∧
    run x (t+143) (-64)=(bit u i || u.tape.stateAt d i) ∧
    run x (t+195) (-82)=run x (t+143) (-64) := by
  have q := (atTurn u d i).installed
  rw [state,clear h] at q
  have r := Gate.reads (f:=update u i) (b:=bit u i)
    (y:=gate (flight (supply (program u) (i+1)))) q
  simp only [←run_add] at r
  exact ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.trans r.2.2.2.1.symm⟩

theorem heads (h : u.Clear d i) :
    (u.atStep d (2*i)).tape.head?=some (run (board u d) (period*i) 7) ∧
    (u.atStep d (2*i+1)).tape.head?=some (run (board u d) (period*i+1) 6) := by
  have q := read h
  rw [Splice.Chime.Source.nextAt,u.reached d i h,q.1,q.2.1]
  exact u.head d i

theorem dead (u : Source) (d : Bool) (i : Nat) :
    state u d i=2 ↔ CTS.halted (u.atStep d (2*i)) := by
  rw [state,Gate.atTwo,hit]

end Rule30.Penta.Toll.Source
