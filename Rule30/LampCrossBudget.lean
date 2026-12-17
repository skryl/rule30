import Rule30.LampMissResult

/-!
Look for a change from zero to one at site six, followed by the
opposite change at site seven. To count the pair, each change must
control a later stationary alarm, with exact cancellation when
both are reversed. Thirteen bits suffice to check a round.
-/
namespace Rule30.Quick.LampCross
open Packet Plan.Packed
open Seven.Library.Steer.Picket.Vault
open LampNand (read every)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

/-- The two flags indicate flips at the sending and receiving sites,
one tick apart. Neither flag is used by the actual run. -/
def joint (v : Nat) (a b : Bool) :=
  Watched.tick true (v ^^^ (if a then 32 else 0)) ^^^ (if b then 64 else 0)

def pre (v t : Nat) (a b : Bool) := sweep (joint v a b) (6-t)
def post (v t : Nat) (a b : Bool) := Watched.tick false (pre v t a b)

def test (v t : Nat) (q a b : Bool) :=
  !(pre v t a b).testBit 0 && LampLag.high (post v t a b) &&
    (mark (post v t a b) == (q ^^ a ^^ b))

def qualifies (x t : Nat) :=
  let v := sweep x t
  let q := mark (Quick.next x)
  !(sweep x (t-1)).testBit 5 && v.testBit 5 && v.testBit 6 &&
    test v t q false false && test v t q false true &&
    test v t q true false && test v t q true true

def event (x : Nat) :=
  qualifies x 1 || qualifies x 2 || qualifies x 3 || qualifies x 4 || qualifies x 5

def validRank (r : Nat) := decide (3≤r ∧ r≤131 ∧ r%2=1)

def start (s : Tree) := decide (∀ i : Fin 8, ∀ j : Fin 1024,
  let x := i.val+8*j.val
  Ready x → every validRank (follow 13 s x)=true ∨ event x=true)

variable {x y t : Nat}

private theorem agreement {u v m : Nat} (h : Agree u v m) (n : Nat) :
    Agree (u ^^^ n) (v ^^^ n) m := by
  intro i k
  rw [Nat.testBit_xor,Nat.testBit_xor,h i k]

theorem sameTest (h : Agree x y 13) (l : t≤5) (q a b : Bool) :
    test (sweep x t) t q a b=test (sweep y t) t q a b := by
  have p : Agree (sweep x t) (sweep y t) (6+(6-t)+1) := Agree.sweep (h.smaller (by omega))
  have r : Agree (pre (sweep x t) t a b) (pre (sweep y t) t a b) 6 :=
    Agree.sweep (agreement ((agreement p _).tick true) _)
  have k : Agree (post (sweep x t) t a b) (post (sweep y t) t a b) 5 := r.tick false
  unfold test LampLag.high
  rw [r 0 (by decide),k 0 (by decide),k 1 (by decide),k.mark (by decide)]

theorem sameRound (h : Agree x y 13) (l : t≤5) : qualifies x t=qualifies y t := by
  have p : Agree (sweep x t) (sweep y t) 7 := Agree.sweep (h.smaller (by omega))
  have q : Agree (sweep x (t-1)) (sweep y (t-1)) 6 := Agree.sweep (h.smaller (by omega))
  have k : Agree (Quick.next x) (Quick.next y) 5 := h.sweep
  simp only [qualifies,k.mark (by decide),p 5 (by decide),p 6 (by decide),q 5 (by decide),
    sameTest h l]

theorem same (h : Agree x y 13) : event x=event y := by
  unfold event
  rw [sameRound h (t:=1) (by decide),sameRound h (t:=2) (by decide),
    sameRound h (t:=3) (by decide),sameRound h (t:=4) (by decide),
    sameRound h (t:=5) (by decide)]

theorem initial {s : Tree} (p : start s=true) (h : Ready x) (m : event x=false) :
    3≤rank s (row x) 1 ∧ rank s (row x) 1≤131 ∧ rank s (row x) 1%2=1 := by
  let y := x%2^13
  have z : y<8192 := Nat.mod_lt _ (by decide)
  have a : Agree x y 13 := Agree.truncate x 13
  have f : Agree y x 13 := fun i l => (a i l).symm
  have r : Ready y := f.ready (by decide) h
  have b : event y=false := (same f).trans m
  have v := of_decide_eq_true p ⟨y%8,by omega⟩ ⟨y/8,by omega⟩
  dsimp only at v
  rw [show y%8+8*(y/8)=y by omega] at v
  have d : Has (row x) 1 13 y := fun i hi =>
    ((right 0 x i).trans (a i hi)).symm
  rw [walk _ _ _ d]
  exact of_decide_eq_true (read ((v r).resolve_right (by rw [b];decide)) _ _)

end Rule30.Quick.LampCross
