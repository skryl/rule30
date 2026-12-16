import Rule30.CompassBellApertureSevenSoundPortRivetFreeCode

/-! Packed eastern trajectories are a proof device. At each live
round the input pair is obtained by twenty ordinary Rule 30 steps.
After a quiet round all twenty-six eastern steps use the fixed
western column, so the next round starts from the evolved word. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Free

def East (x : Row) (z : Nat) := ∀i : Nat,x (1+↑i)=z.testBit i
def next (c : Bool) (z : Nat) := ((z <<< 1) ||| c.toNat) ^^^ (z ||| (z >>> 1))
def drive (z : Nat) : Nat → Nat
  | 0 => z
  | t+1 => next (card true true t).1 (drive z t)

variable {x : Row} {z k j : Nat}

theorem written (z : Nat) : East (packed z) z := by
  intro i
  rw [packed,install,if_neg (by omega),show ((1:Int)+↑i-1).toNat=i by omega]

theorem East.step (r : East x z) : East (Rule30.step x) (next (x 0) z) := by
  intro i
  rw [next,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_or,Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft,Rule30.step,r,show (1:Int)+↑i+1=1+↑(1+i:Nat) by omega,r]
  cases i with
  | zero =>
    change localRule (x 0) _ _=_
    cases x 0 <;> simp [localRule,Nat.testBit_one_eq_true_iff_self_eq_zero]
  | succ i =>
    rw [show (1:Int)+↑(i+1:Nat)-1=1+↑i by omega,r]
    cases x 0 <;> simp [localRule,Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem East.trace (r : East x z) (l : k≤26)
    (a : ∀i<k,Aligned (run x i) (wave Loop.high) i) : East (run x k) (drive z k) := by
  induction k with
  | zero => exact r
  | succ k ih =>
    have m := (ih (by omega) (fun i u=>a i (by omega))).step
    rw [(a k (by omega)).mid,localCard _ (by omega)] at m
    exact m

theorem East.before (r : East x z) (h : Entry x) : East (run x 20) (drive z 20) :=
  r.trace (by decide) (fun _ l=>(arriving h (by omega)).1)

theorem East.query (r : East x z) (h : Entry x) : ask (run x 20)=pair (drive z 20) := by
  let a := r.before h
  exact congr (congrArg check (a 0)) (a 2)

theorem East.after (r : East x z) (h : Entry x) (q : ask (run x 20)=false) :
    East (run x 26) (drive z 26) := by
  apply r.trace (by decide)
  intro i l
  by_cases m : i≤20
  · exact (arriving h m).1
  obtain ⟨u,rfl⟩ : ∃u:Nat,i=20+u := ⟨i-20,by omega⟩
  exact (closing h q (by omega)).1

def iter (z : Nat) : Nat → Nat
  | 0 => z
  | j+1 => drive (iter z j) 26

theorem East.stages (r : East x z) (h : Entry x) (v : Open x j) :
    East (run x (26*j)) (iter z j) := by
  induction j with
  | zero => exact r
  | succ j ih =>
    have u : Open x j := fun _ l=>v _ (by omega)
    have g := v j (by omega)
    rw [launch,input,run_add] at g
    rw [Nat.mul_succ,run_add]
    exact (ih u).after (renew h u) g

theorem East.contacts (r : East x z) (h : Entry x) (v : Open x j) :
    East (input x j) (drive (iter z j) 20) := by
  rw [input,run_add]
  exact (r.stages h v).before (renew h v)

theorem East.launch (r : East x z) (h : Entry x) (v : Open x j) :
    launch x j=pair (drive (iter z j) 20) := by
  rw [Free.launch,input,run_add]
  exact (r.stages h v).query (renew h v)

end Free

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
