import Rule30.HiddenFollowPathGuard

/-!
Neither 17-site marker used by the fixed station occurs anywhere
on an idle command tape, including across instruction boundaries.
This is independent of the command sequence and the clock phase.
-/
namespace Rule30.HiddenFollow.Phase.Path
open HiddenTile
open Grid.Revisit.PhaseCounter.Delay.Scan (pattern Mark)
open Plan.Packed (ones ones_bit join)

def pairWord (a b : Bool) (p : Nat) :=
  join 1 (span a) (body a p) (body b (p+21))

def spots (n q : Nat) (d : Bool) : Nat → Nat
  | 0 => ones n
  | k+1 => spots n q d k &&&
      (if (pattern d).testBit k then q >>> k else (q >>> k) ^^^ ones n)

set_option maxRecDepth 8000
set_option maxHeartbeats 30000000
set_option Elab.async false

theorem checked (a b : Bool) : ∀p : Fin 34, ∀d,
    spots (span a) (pairWord a b p.val) d 17=0 := by
  cases a <;> cases b <;> decide +kernel

theorem excluded (a b d : Bool) (p : Nat) :
    spots (span a) (pairWord a b p) d 17=0 := by
  have h := checked a b ⟨p%34,by omega⟩ d
  simp only [pairWord,body,Nat.mod_mod,show (p%34+21)%34=(p+21)%34 by omega] at h ⊢
  exact h

theorem track {n q i k : Nat} {d : Bool} (l : i<n)
    (e : ∀u,u<k → q.testBit (i+u)=(pattern d).testBit u) :
    (spots n q d k).testBit i=true := by
  induction k with
  | zero => rw [spots,ones_bit,decide_eq_true l]
  | succ k ih =>
    rw [spots,Nat.testBit_and,ih (fun u a => e u (by omega)),Bool.true_and]
    split <;> rename_i w
    · rw [Nat.testBit_shiftRight,Nat.add_comm k i,e k (by omega),w]
    rw [Nat.testBit_xor,Nat.testBit_shiftRight,Nat.add_comm k i,e k (by omega),ones_bit,
      decide_eq_true l,Bool.eq_false_iff.mpr w]
    rfl

private theorem lo {n i x y : Nat} (l : i<n) :
    (join 1 n x y).testBit i=x.testBit i := by
  simpa only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] using
    (Plan.Packed.join_left (x:=x) (y:=y) (show 0<1 by decide) l)

private theorem hi {n i x y : Nat} (l : n≤i) :
    (join 1 n x y).testBit i=y.testBit (i-n) := by
  simpa only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] using
    (Plan.Packed.join_right (x:=x) (y:=y) (L:=1) (j:=0) l)

variable {x : Row} {i j : Int} {p : Nat} {v : List Bool} {b d : Bool}

theorem quiet (h : Cold x j p v) (u : i<j) (w : j-↑(distance v)≤i)
    (edge : ∀k : Nat,k<16 → j+↑k<i+17 → x (j+↑k)=(body b (p+21)).testBit k) :
    ¬Mark x i d := by
  induction v generalizing j p b with
  | nil => rw [distance] at w;omega
  | cons a v ih =>
    rw [distance] at w
    rw [Cold] at h
    by_cases f : i<j-↑(span a)
    · apply ih (b:=a) h.2 f (by omega)
      intro k l _
      rw [h.1 k (by have : 16<span a := by cases a <;> decide
                    omega),body,body,show (p+13+21)%34=p%34 by omega]
    intro g
    let z := (i-(j-↑(span a))).toNat
    have r : z<span a := by unfold z;omega
    have e : ∀k,k<17 → (pairWord a b p).testBit (z+k)=(pattern d).testBit k := by
      intro k l
      rw [←g k l,pairWord]
      by_cases c : z+k<span a
      · rw [lo c,show i+↑k=j-↑(span a)+↑(z+k:Nat) by unfold z;omega,h.1 _ c]
      rw [hi (by omega),show i+↑k=j+↑(z+k-span a:Nat) by unfold z at *;omega,
        edge _ (by omega) (by unfold z at *;omega)]
    have t := track r e
    rw [excluded,Nat.zero_testBit] at t
    contradiction

theorem dark (h : Cold x j p v) (u : i+16<j) (w : j-↑(distance v)≤i) (d : Bool) :
    ¬Mark x i d := quiet (b:=false) h (by omega) w (fun _ _ _ => by omega)

end Rule30.HiddenFollow.Phase.Path
