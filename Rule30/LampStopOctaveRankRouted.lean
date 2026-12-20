import Rule30.LampStopOctaveRankRoutedCheck

/-!
The next eight western sites add one independent operand to
the physical three-way compactor and subsequent conditional toggle.
-/
namespace Rule30.LampStop.Octave.Rank.Routed
open HiddenTile (Strip tick)
open HiddenFollow.Phase (eff)
open Half (clock)
open Half.Band (Layer Idle)
open HiddenTile.Relay (put)
open TrackSpool.Quotient.Delay
open TrackSpool.Quotient.Delay.Pace
open Ruler (frame)

def edge (t : Nat) := eff (state t)

private theorem lap (k : Nat) : Layer clock 29 (bank k) 68=bank (k+1) := by
  have e := blocks ⟨k%1024,by omega⟩
  dsimp only [bank] at e
  rw [Nat.mod_mod,show k%1024%64=k%64 by omega,
    show (k%1024+1)%1024=(k+1)%1024 by omega,show (k%1024+1)%64=(k+1)%64 by omega] at e
  exact e

private theorem bound (t : Nat) : state t<2^29 := by
  unfold state
  cases t%68 with
  | zero => rw [Layer,bank];exact Nat.mod_lt _ (by decide)
  | succ i => rw [Layer];exact Nat.mod_lt _ (by decide)

theorem stable (t : Nat) : state t<2^29 ∧ eff (state t)=edge t ∧
    ∀q : Fin 4,eff q.val=clock t → tick (2^29*q.val+state t)%2^29=state (t+1) := by
  refine ⟨bound t,rfl,?_⟩
  intro q e
  rw [effective (bound t) q,e,show clock t=clock (t%68) by simp [clock],state,←Layer,state]
  by_cases h : t%68=67
  · rw [h,show (t+1)%68=0 by omega,show (t+1)/68=t/68+1 by omega]
    exact lap (t/68)
  rw [show (t+1)/68=t/68 by omega,show (t+1)%68=t%68+1 by omega]

theorem installed {x : Row} {a b d v : Bool} {m : Nat}
    (z : Strip x (-29) 29 plate)
    (h : Idle clock x 0 (146+68*m)) (p : m%1024=index a b d v%1024) :
    Strip (frame x (146+68*m)) (-29) 29 (base a b d v) := by
  have w : Strip x (0-↑(29:Nat)) 29 (state 0) := z
  have g := (Half.Band.idle (by decide) stable w h).1
  have e : state (146+68*m)=state (146+68*index a b d v) := by
    unfold state bank
    rw [show (146+68*m)/68%1024=(146+68*index a b d v)/68%1024 by omega,
      show (146+68*m)/68%64=(146+68*index a b d v)/68%64 by omega,
      show (146+68*m)%68=(146+68*index a b d v)%68 by omega]
  rw [e,indexed] at g
  exact g


def result (a b c d v : Bool) := v ^^ (if c then b ^^ d else !a || b)
def Run (y : Row) (a b c d v : Bool) :=
  Next.Lane y a b c d ∧ frame y 19 (-29)=v ∧ frame y 24 (-29)=result a b c d v

def combined (a b c d v : Bool) := 2^29*(Charge.word a%2^27)+base b c d v
def word (a b c d v e : Bool) :=
  Select.advance (HiddenTile.Cascade.change (combined a b c d v) 37 e) 19

private theorem check (a b c d v e : Bool) :
    (word a b c d v e).testBit 0=v ∧
    (Select.advance (word a b c d v e) 5).testBit 0=result e b c d v := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases v <;> cases e <;> decide +kernel

variable {x : Row} {a b c d v : Bool} {m : Nat}

theorem gate (z : Strip x (-29) 29 plate)
    (h : Idle clock x 0 (146+68*m))
    (r : Strip (frame x (146+68*m)) 0 (Charge.room a) (Charge.word a))
    (p : m%1024=index b c d v%1024) :
    Strip (frame x (146+68*m)) (-29) 56 (combined a b c d v) :=
  HiddenTile.Pace.join (installed z h p) (r.trim (m:=27) (by cases a <;> decide) rfl)
    (by cases b <;> cases c <;> cases d <;> cases v <;> decide)

theorem seat (z : Strip x (-29) 29 plate) : Strip x (-21) 21 Next.seat := by
  intro i l
  rw [show (-21:Int)+↑i=(-29:Int)+↑(i+8:Nat) by omega]
  exact (z (i+8) (by omega)).trans
    ((by decide : ∀i : Fin 21,plate.testBit (i.val+8)=Next.seat.testBit i.val) ⟨i,l⟩)

theorem clocked (p : m%1024=index b c d v%1024) :
    m%512=Next.index b c d%512 := by unfold index at p;omega

theorem pulse (q : Strip x (-29) 56 (combined a b c d v)) (e : Bool) :
    Strip (frame (put x 8 e) 19) (-29) 18 (word a b c d v e) :=
  Select.steps (HiddenTile.Cascade.edit q 37 e) 19

theorem last (q : Strip x (-29) 56 (combined a b c d v)) (e : Bool) :
    frame (put x 8 e) 19 (-29)=v ∧ frame (put x 8 e) 24 (-29)=result e b c d v := by
  have f := pulse q e
  obtain ⟨i,j⟩ := check a b c d v e
  rw [show 24=19+5 from rfl,Ruler.add]
  exact ⟨(f 0 (by decide)).trans i,(Select.steps f 5 0 (by decide)).trans j⟩

theorem handoff (z : Strip x (-29) 29 plate)
    (h : Idle clock x 0 (146+68*m))
    (r : Strip (frame x (146+68*m)) 0 (Charge.room a) (Charge.word a))
    (p : m%1024=index b c d v%1024) :
    let y := frame x (146+68*m)
    Head y a b c ∧ Blank y ∧ Run y a b c d v ∧ ∀e,Run (put y 8 e) e b c d v := by
  have q := gate z h r p
  obtain ⟨f,g,l,w⟩ := Next.handoff (seat z) h r (clocked p)
  have k := last q a
  rw [Rank.ordinary (Next.first (seat z) h r (clocked p))] at k
  exact ⟨f,g,⟨l,k⟩,fun e => ⟨w e,last q e⟩⟩

end Rule30.LampStop.Octave.Rank.Routed
