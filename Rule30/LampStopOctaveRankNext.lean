import Rule30.LampStopOctaveRankNextCheck

/-!
A fourth operand is present at the same row as the compacted
unary word. The next Rule 30 tick toggles that bit if at least
one of the three heads was set.
-/
namespace Rule30.LampStop.Octave.Rank.Next
open HiddenTile (Strip tick)
open HiddenFollow.Phase (eff)
open Half (clock)
open Half.Band (Layer Idle)
open HiddenTile.Relay (put)
open TrackSpool.Quotient.Delay
open TrackSpool.Quotient.Delay.Pace
open Ruler (frame)

def edge (t : Nat) := eff (state t)

private theorem lap (k : Nat) : Layer clock 21 (bank k) 68=bank (k+1) := by
  have e := blocks ⟨k%512,by omega⟩
  dsimp only [bank] at e
  rw [Nat.mod_mod,show (k%512+1)%512=(k+1)%512 by omega] at e
  exact e

private theorem bound (t : Nat) : state t<2^21 := by
  unfold state
  cases t%68 with
  | zero => rw [Layer,bank];exact Nat.mod_lt _ (by decide)
  | succ i => rw [Layer];exact Nat.mod_lt _ (by decide)

theorem stable (t : Nat) : state t<2^21 ∧ eff (state t)=edge t ∧
    ∀q : Fin 4,eff q.val=clock t → tick (2^21*q.val+state t)%2^21=state (t+1) := by
  refine ⟨bound t,rfl,?_⟩
  intro q e
  rw [effective (bound t) q,e,show clock t=clock (t%68) by simp [clock],state,←Layer,state]
  by_cases h : t%68=67
  · rw [h,show (t+1)%68=0 by omega,show (t+1)/68=t/68+1 by omega]
    exact lap (t/68)
  rw [show (t+1)/68=t/68 by omega,show (t+1)%68=t%68+1 by omega]

theorem installed {x : Row} {a b d : Bool} {m : Nat}
    (z : Strip x (-21) 21 seat)
    (h : Idle clock x 0 (146+68*m)) (p : m%512=index a b d%512) :
    Strip (frame x (146+68*m)) (-21) 21 (base a b d) := by
  have w : Strip x (0-↑(21:Nat)) 21 (state 0) := z
  have g := (Half.Band.idle (by decide) stable w h).1
  have e : state (146+68*m)=state (146+68*index a b d) := by
    unfold state bank
    rw [show (146+68*m)/68%512=(146+68*index a b d)/68%512 by omega,
      show (146+68*m)%68=(146+68*index a b d)%68 by omega]
  rw [e,indexed] at g
  exact g

def Lane (y : Row) (a b c d : Bool) :=
  let x := frame y 19
  Output x a b c ∧ x (-21)=d ∧ x (-20)=(a || (b && c)) ∧
    frame y 20 (-21)=(d ^^ (a || b || c))

def combined (a b c d : Bool) := 2^21*(Charge.word a%2^27)+base b c d
def active (a b c d e : Bool) :=
  Select.advance (HiddenTile.Cascade.change (combined a b c d) 29 e) 19

private theorem check (a b c d : Bool) :
    (combined a b c d).testBit 0=(b ^^ c ^^ d) ∧
    ∀e : Bool,(active a b c d e).testBit 0=d ∧
      (active a b c d e).testBit 1=(e || (b && c)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

variable {x : Row} {a b c d : Bool} {m : Nat}

theorem gate (z : Strip x (-21) 21 seat)
    (h : Idle clock x 0 (146+68*m))
    (v : Strip (frame x (146+68*m)) 0 (Charge.room a) (Charge.word a))
    (p : m%512=index b c d%512) :
    Strip (frame x (146+68*m)) (-21) 48 (combined a b c d) :=
  HiddenTile.Pace.join (installed z h p) (v.trim (m:=27) (by cases a <;> decide) rfl)
    (by cases b <;> cases c <;> cases d <;> decide)

theorem first (z : Strip x (-21) 21 seat)
    (h : Idle clock x 0 (146+68*m))
    (v : Strip (frame x (146+68*m)) 0 (Charge.room a) (Charge.word a))
    (p : m%512=index b c d%512) :
    Strip (frame x (146+68*m)) (-19) 46 (Rank.input a b c) := by
  have w : Strip x (-19) 19 seed := by
    intro i l
    rw [show (-19:Int)+↑i=(-21:Int)+↑(i+2:Nat) by omega]
    exact (z (i+2) (by omega)).trans
      ((by decide : ∀i : Fin 19,seat.testBit (i.val+2)=seed.testBit i.val) ⟨i,l⟩)
  exact Rank.gate w h v (by unfold index at p;omega)

theorem decoded (w : Strip x (-21) 48 (combined a b c d)) :
    x (-21)=(b ^^ c ^^ d) := (w 0 (by decide)).trans (check a b c d).1

theorem pulse (w : Strip x (-21) 48 (combined a b c d)) (e : Bool) :
    Strip (frame (put x 8 e) 19) (-21) 10 (active a b c d e) :=
  Select.steps (HiddenTile.Cascade.edit w 29 e) 19

theorem advance {y : Row} (g : Output (frame y 19) a b c)
    (i : frame y 19 (-21)=d) (k : frame y 19 (-20)=(a || (b && c))) :
    Lane y a b c d := by
  refine ⟨g,i,k,?_⟩
  rw [show 20=19+1 from rfl,HiddenTile.advance,i,
    show (-21:Int)+1= -20 by decide,show (-21:Int)+2= -19 by decide,k,g.1]
  cases a <;> cases b <;> cases c <;> rfl

theorem altered (w : Strip x (-21) 48 (combined a b c d))
    (f : Strip x (-19) 46 (Rank.input a b c)) (e : Bool) :
    Lane (put x 8 e) e b c d := by
  have z := pulse w e
  obtain ⟨i,k⟩ := (check a b c d).2 e
  exact advance (Rank.causal f e) ((z 0 (by decide)).trans i) ((z 1 (by decide)).trans k)

theorem handoff (z : Strip x (-21) 21 seat)
    (h : Idle clock x 0 (146+68*m))
    (v : Strip (frame x (146+68*m)) 0 (Charge.room a) (Charge.word a))
    (p : m%512=index b c d%512) :
    let y := frame x (146+68*m)
    Head y a b c ∧ Blank y ∧ Lane y a b c d ∧ ∀e,Lane (put y 8 e) e b c d := by
  have w := gate z h v p
  have f := first z h v p
  have q := altered w f a
  rw [Rank.ordinary f] at q
  exact ⟨(Rank.starts f).1,(Rank.starts f).2,q,altered w f⟩

end Rule30.LampStop.Octave.Rank.Next
