import Rule30.TransitFilmQuiet
import Rule30.Carrier

/-!
The left-moving stack. A finite prefix counted from the left edge
evolves independently. Its exact return after sixteen ticks at the
specified preparation age is checked for each witness.
-/
namespace Rule30.Transit.Film
open Ruler (frame)
open Carrier (ray)
open Plan.Packed (ones)

structure West where
  base : Nat
  width : Nat
  raw : Nat

namespace West

def phase : Nat := 16

def rows (w : West) (t : Nat) :=
  Nat.rec (motive:=fun _ => Nat) w.raw (fun _ v =>
    Nat.land (Nat.xor (Nat.shiftLeft v 2) (Nat.lor (Nat.shiftLeft v 1) v))
      (ones w.width)) t

private theorem stepRows (w : West) (t : Nat) :
    w.rows (t+1)=((w.rows t <<< 2) ^^^ ((w.rows t <<< 1) ||| w.rows t)) &&& ones w.width :=
  rfl

def offset (w : West) (s : Nat) := 2*(s-w.base)

def returned (w : West) (n s : Nat) :=
  w.base≤s ∧ w.offset s+n+3≤w.width ∧
    (w.rows (s+phase) ^^^ w.rows s) &&& ones (w.offset s+n+3)=0

def gather (w : West) (s i n : Nat) :=
  Nat.rec (motive:=fun _ => Nat) 0 (fun j v =>
    Nat.lor v (Nat.shiftLeft
      (Nat.land (Nat.shiftRight (w.rows (s+j)) (w.offset s+i)) 1) j)) n

theorem gather_bit (w : West) (s i n t : Nat) :
    (w.gather s i n).testBit t=(decide (t<n) && (w.rows (s+t)).testBit (w.offset s+i)) := by
  induction n with
  | zero => simp [show w.gather s i 0=0 from rfl]
  | succ n ih =>
    change (w.gather s i n |||
      (((w.rows (s+n) >>> (w.offset s+i)) &&& 1) <<< n)).testBit t=_
    rw [Nat.testBit_or,ih,Nat.testBit_shiftLeft,Nat.testBit_and,Nat.testBit_shiftRight]
    by_cases a : n=t
    · subst t;simp
    rw [show (1:Nat).testBit (t-n)=decide (t-n<1) from
      (show (1:Nat)=ones 1 by decide).symm ▸ Plan.Packed.ones_bit 1 _]
    have u : t<n+1 ↔ t<n := by omega
    by_cases b : n≤t
    · simp [u,b,show ¬t-n<1 by omega]
    simp [u,b]

def col (w : West) (s i : Nat) := w.gather s i phase

def sample (w : West) (m : Mark) (k s : Nat) :=
  m.both phase (w.col s k) (roll phase m.dt (w.col s (k+1)))

def stop (w : West) (m : Mark) (B : Nat) (ss : List Nat) :=
  Cut.mk phase (fun k => avoid phase (w.sample m k) ss) B

variable {x : Row} {w : West} {s n : Nat}

structure Fits (w : West) (x : Row) : Prop where
  edge : Center.Edge x 0
  start : ∀ i : Nat, i<w.width → w.raw.testBit i=x i

theorem Fits.read (h : w.Fits x) (t i : Nat) (b : i<w.width) :
    (w.rows t).testBit i=ray x t i := by
  induction t generalizing i with
  | zero =>
    rw [show w.rows 0=w.raw by rfl,h.start i b,ray,run]
    simp
  | succ t ih =>
    have shift (d : Nat) : ((w.rows t) <<< d).testBit i=ray x t (i-↑d) := by
      rw [Nat.testBit_shiftLeft]
      by_cases a : d≤i
      · rw [decide_eq_true a,Bool.true_and,ih _ (by omega),Int.ofNat_sub a]
      rw [decide_eq_false a,Bool.false_and,ray]
      exact ((h.edge.after t).2 _ (by omega)).symm
    rw [stepRows,Nat.testBit_and,Plan.Packed.ones_bit,decide_eq_true b,Bool.and_true,
      Nat.testBit_xor,Nat.testBit_or,shift 2,shift 1,ih i b,Carrier.advance]
    rfl

theorem Fits.loop (h : w.Fits x) (c : w.returned n s) (t : Nat)
    (j : Int) (b : j≤w.offset s+n+2) :
    ray x (s+t) j = ray x (s+t%phase) j := by
  have r : Carrier.Agree (w.offset s+n+2) (ray x (s+phase)) (ray x s) := by
    intro i a
    by_cases e : i<0
    · rw [ray,ray,(h.edge.after _).2 _ (by omega),(h.edge.after _).2 _ (by omega)]
    have g := c.2.1
    have v := congrArg (fun z : Nat => z.testBit i.toNat) c.2.2
    dsimp only at v
    rw [Nat.testBit_and,Nat.testBit_xor,Plan.Packed.ones_bit,decide_eq_true (by omega),
      Bool.and_true,h.read _ _ (by omega),h.read _ _ (by omega),
      Int.toNat_of_nonneg (by omega),Nat.zero_testBit] at v
    simpa using v
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : t<phase
    · rw [Nat.mod_eq_of_lt e]
    have p : 0<phase := by decide
    have y := r.after (t-phase) j b
    rw [←Carrier.add,←Carrier.add,show s+phase+(t-phase)=s+t by omega] at y
    rw [y,ih (t-phase) (by omega),←Nat.mod_eq_sub_mod (show phase≤t by omega)]

theorem Fits.column (h : w.Fits x) (c : w.returned n s) (t i : Nat) (b : i<n+3) :
    (w.col s i).testBit (t%phase)=ray x (s+t) (w.offset s+i) := by
  have g := c.2.1
  rw [col,gather_bit,decide_eq_true (Nat.mod_lt t (by decide : 0<phase)),
    Bool.true_and,h.read _ _ (by omega),h.loop c t _ (by omega),Int.ofNat_add]

theorem crossing {r : Nat → Int} {F : Row → Prop} {m : Mark} {B : Nat} {ss : List Nat}
    (path : Drift.Inside r) (h : w.Fits x)
    (cert : (w.stop m B ss).shut n=true)
    (silent : ∀ s ∈ ss, Quiet x F s ∧ w.returned n s)
    (here : r 0+2*(w.base:Int)≤1) (lo : r 0<0) :
    m.seen r F := by
  let d (t : Nat) : Int := r t+t+2*w.base
  apply cut (m:=m) (d:=d) (f:=w.sample m) (by decide : 0<phase) cert
  · unfold d;omega
  · intro t;have := path.walk t;unfold d;omega
  · obtain ⟨t,z⟩ := path.left n
    exact ⟨t,by unfold d;omega⟩
  intro s a
  obtain ⟨⟨y,l,g⟩,c⟩ := silent s a
  refine ⟨y,l,?_⟩
  intro t k eq hk v
  have p : 0<phase := by decide
  have q : r t-t<0 := by
    clear v eq
    induction t with
    | zero => simpa
    | succ t ih => have := path.walk t;omega
  have f : m.dt≤1 := by unfold Mark.dt;cases m.later <;> decide
  have y₁ := g t (r t-t) (by omega)
  have y₂ := g (t+m.dt) (r t+m.dx-↑(t+m.dt)) (by unfold Mark.dx;omega)
  have u := c.1
  unfold d at eq
  rw [sample,Mark.both_bit _ (Nat.mod_lt _ p),roll_bit p _ _ (Nat.mod_lt _ p),
    Nat.add_mod_mod,Nat.add_comm m.dt t,h.column c _ _ (by omega),h.column c _ _ (by omega)] at v
  rw [Mark.hits]
  rw [frame,Int.sub_add_cancel,frame] at y₁ y₂
  rw [y₁,y₂]
  simp only [ray] at v
  rw [show r t-↑t+↑(s+t)=↑(w.offset s)+↑k-↑(s+t) by unfold offset;omega,
      show r t+m.dx-↑(t+m.dt)+↑(s+(t+m.dt))=
        ↑(w.offset s)+↑(k+1)-↑(s+(t+m.dt)) by unfold offset Mark.dx;omega]
  exact v

end West
end Rule30.Transit.Film
