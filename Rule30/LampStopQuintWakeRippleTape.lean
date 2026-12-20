import Rule30.LampStopQuintWakeRippleGate

/-!
Assemble a whole finite ripple adder on a single initial row.
All operands sit west of the incoming carry. To prepare a new
stage, the only two boundary bits needed by the inverse come from
the current digit and blank stock. The incoming carry and the live
eastern fields are outside their cones of dependence.
-/
namespace Rule30.LampStop.Quint.Wake.Ripple
open HiddenTile (Strip)
open Ruler (frame)
open HiddenTile.Restart (under realized)
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 14000

def slide (a : Int) (x : Row) : Row := fun j => x (j-a)
theorem moved (a : Int) (x : Row) (t : Nat) : run (slide a x) t=slide a (run x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext j
    rw [run,ih,step,slide,slide,slide,slide,run,step,
      show j-1-a=j-a-1 by omega,show j+1-a=j-a+1 by omega]

variable {x : Row} {c : Bool} {j : Int} {t : Nat}

theorem movedPair (a : Int) (h : Pair x j true c) : Pair (slide a x) (j+a) true c := by
  constructor
  · intro k i l
    rw [slide,show j+a-60*(↑k+1)+↑i-a=j-60*(↑k+1)+↑i by omega]
    exact h.1 k i l
  intro i l
  rw [slide,show j+a+↑i-a=j+↑i by omega]
  exact h.2 i l

theorem commonWest (h : Pair x 420 true c) (i : Int) (a : i<420) : x i=stock 0 i := by
  let u := (419-i).toNat/60
  let k := (i-420+60*(↑u+1)).toNat
  have p := h.1 u k (by unfold k u;omega)
  rw [show 420-60*(↑u+1)+↑k=i by unfold k u;omega] at p
  rw [p,stock,show ((i-0)%60).toNat=k by unfold k u;omega]

def cut : Int := -2035

def edge (p : Digit) (t k : Nat) : Bool :=
  run (entry (stock 0) p) t (cut-↑(ticks p)+↑k+↑t)
def drive (p : Digit) (t : Nat) :=
  (edge p t 0).toNat+2*(edge p t 1).toNat

def tape : List Digit → Row
  | [] => stock 0
  | p::w => fun i =>
    if i<cut-↑(ticks p) then under (drive p) cut (ticks p) (slide (-780) (tape w)) i
    else entry (stock 0) p i

def machine (x : Row) (w : List Digit) : Row := fun i =>
  if i< -1255 then tape w i else x i

theorem channel (x : Row) (p : Digit) (w : List Digit) (i : Int)
    (l : cut-↑(ticks p)≤i) : machine x (p::w) i=entry x p i := by
  rw [machine]
  split
  · rename_i e
    simp only [tape]
    rw [if_neg (by omega),entry,entry,Meet.plan,Meet.plan,
      if_pos (by omega),if_pos (by omega)]
  rw [entry,Meet.plan,if_neg (by omega)]

theorem corridor (x : Row) (p : Digit) (w : List Digit) (t : Nat) (i : Int)
    (l : cut-↑(ticks p)+↑t≤i) :
    run (machine x (p::w)) t i=run (entry x p) t i := by
  apply light_cone
  intro z a _
  exact channel _ _ _ _ (by omega)

theorem boundary (h : Pair x 420 true c) (p : Digit) (w : List Digit) (l : t<ticks p) :
    Strip (frame (machine x (p::w)) t) (cut-↑(ticks p)) 2 (drive p t) := by
  have e : ∀i<420,entry x p i=entry (stock 0) p i := by
    intro i z
    rw [entry,entry,Meet.plan,Meet.plan,commonWest h i z]
  have v : ticks p ≤ 2340 := by unfold ticks;split <;> decide
  intro k u
  rw [frame,corridor _ _ _ _ _ (by omega),sameWest 420 e _ _ (by unfold cut;omega),drive]
  change edge p t k=_
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
  · exact (by decide : ∀a b : Bool,a=(a.toNat+2*b.toNat).testBit 0) _ _
  exact (by decide : ∀a b : Bool,b=(a.toNat+2*b.toNat).testBit 1) _ _

def after (x : Row) (p : Digit) := slide 780 (run (entry x p) (ticks p))

theorem ready (h : Pair x 420 true c) (p : Digit) : Pair (after x p) 420 true (nextBit c p) :=
  movedPair 780 (leaves h p)

/-- The entire remainder is already installed at the handoff. -/
theorem resume (h : Pair x 420 true c) (p : Digit) (w : List Digit) :
    run (machine x (p::w)) (ticks p)=slide (-780) (machine (after x p) w) := by
  funext i
  rw [slide,machine,show i- -780=i+780 by omega]
  by_cases a : i<cut
  · rw [if_pos (by unfold cut at a;omega)]
    have q := realized (t:=0) (j:=cut) (d:=ticks p) (x:=machine x (p::w))
      (c:=drive p) (y:=slide (-780) (tape w)) (by
        intro z u
        rw [run,machine,if_pos (by unfold cut at u;omega)]
        simp only [tape,if_pos u])
      (fun k u => by rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero];exact boundary h p w u) i a
    rwa [Nat.zero_add,slide,show i- -780=i+780 by omega] at q
  rw [if_neg (by unfold cut at a;omega),corridor _ _ _ _ _ (by omega),
    after,slide,show i+780-780=i by omega]

theorem output (h : Pair x 420 true c) (p : Digit) (w : List Digit) :
    run (machine x (p::w)) 1352 40=sum c p := by
  rw [corridor _ _ _ _ _ (by unfold cut;omega),answer h]

end Rule30.LampStop.Quint.Wake.Ripple
