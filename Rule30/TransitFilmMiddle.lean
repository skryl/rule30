import Rule30.TransitFilmQuiet

/-!
Origins in the remaining finite interval. The mask at tick t includes
all positions of walks surviving every test up to t. The packed
coordinates move right by one site per tick. A temporal pair reads
one coordinate lower on the next row.
-/
namespace Rule30.Transit.Film
open Drift (Walk atRay spread spread_ok)
open Plan.Packed (ones update)
open Packet (evolve)
open Ruler (frame)

namespace Mask

def step (v : Nat) := Nat.xor v (Nat.lor (Nat.shiftRight v 1) (Nat.shiftRight v 2))

def steps (a t : Nat) := Nat.rec (motive:=fun _ => Nat) a (fun _ v => step v) t

/-- Force evaluation between blocks to keep kernel stack use small. -/
def blocks (a : Nat) : Nat → Nat
  | 0 => a
  | n+1 => match blocks a n with
           | 0 => steps 0 256
           | v+1 => steps (v+1) 256

def load (a s : Nat) := steps (blocks a (s/256)) (s%256)

theorem add (a b c : Nat) : evolve (evolve a b) c=evolve a (b+c) := by
  induction b generalizing a with
  | zero => simp [evolve]
  | succ b ih =>
    rw [evolve,ih,show b+1+c=b+c+1 by omega,evolve]

theorem steps_eq (a t : Nat) : steps a t=evolve a t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change evolve (steps a t) 1=_
    rw [ih,add]

theorem load_eq (a s : Nat) : load a s=evolve a s := by
  have h (i : Nat) : blocks a i=evolve a (256*i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [blocks,Nat.mul_succ,←add a _ 256,←ih]
      cases blocks a i <;> exact steps_eq _ _
  rw [load,steps_eq,h,add,Nat.div_add_mod]

end Mask

structure Middle where
  L : Nat
  W : Nat
  T : Nat
  raw : Nat

namespace Middle

def row (c : Middle) (s t : Nat) := Mask.steps (Mask.load c.raw s) t

def sample (c : Middle) (m : Mark) (t s : Nat) :=
  m.both c.W (c.row s t)
    (if m.later then c.row s (t+1) <<< 1 else c.row s t >>> 1)

def safe (c : Middle) (m : Mark) (ss : List Nat) (t : Nat) :=
  avoid c.W (c.sample m t) ss

def reached (c : Middle) (m : Mark) (ss : List Nat) : Nat → Nat
  | 0 => (ones c.W ^^^ ones (2*c.T+1)) &&& c.safe m ss 0
  | t+1 => spread (c.reached m ss t) &&& c.safe m ss (t+1)

def Fits (c : Middle) (x : Row) := ∀ t i : Nat, i≤c.L →
    (evolve c.raw t).testBit i=frame x t (↑i-c.L)

variable {x : Row} {c : Middle} {F : Row → Prop} {m : Mark} {r : Nat → Int}

theorem Fits.read (h : c.Fits x) (s t i : Nat) (a : i≤c.L) :
    (c.row s t).testBit i=frame x (s+t) (↑i-c.L) := by
  rw [row,Mask.steps_eq,Mask.load_eq,Mask.add,h _ _ a]

theorem Fits.hit (h : c.Fits x) (u : c.W≤c.L) {s : Nat} (g : Quiet x F s)
    {t : Nat} (l : 1≤r t+c.L-t) (a : r t+c.L-t<c.W)
    (z : (c.sample m t s).testBit (atRay r c.L t)=true) : m.seen r F := by
  let i := atRay r c.L t
  have e : (i:Int)=r t+c.L-t := by unfold i atRay;omega
  have hi : i<c.W := by omega
  obtain ⟨y,b,q⟩ := g
  refine ⟨y,b,t,?_⟩
  rw [sample,Mark.both_bit _ hi,h.read s t _ (by omega),←q _ _ (by omega),
    frame,show (i:Int)-c.L+t=r t by omega] at z
  refine ⟨z.1,?_⟩
  have v := z.2
  cases m with
  | mk d a b =>
    cases d
    · change run y t (r t+1)=b
      change (c.row s t >>> 1).testBit i=b at v
      rw [Nat.testBit_shiftRight,h.read _ _ _ (by omega),←q _ _ (by omega),frame,
        show ↑(1+i:Nat)-(c.L:Int)+t=r t+1 by omega] at v
      exact v
    change run y (t+1) (r t+0)=b
    change (c.row s (t+1) <<< 1).testBit i=b at v
    rw [Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,
      h.read _ _ _ (by omega),←q _ _ (by omega),frame,
      show ↑(i-1:Nat)-(c.L:Int)+↑(t+1:Nat)=r t+0 by omega] at v
    exact v

theorem crossing {ss : List Nat} (path : Walk r)
    (h : c.Fits x) (u : c.W≤c.L)
    (cert : c.reached m ss c.T=0)
    (silent : ∀ s ∈ ss, Quiet x F s)
    (lo : 2*(c.T:Int)+1≤r 0+c.L) (hi : r 0+c.L<c.W) :
    m.seen r F := by
  apply Classical.byContradiction
  intro g
  have a (t : Nat) (v : 1≤r t+c.L-t) (w : r t+c.L-t<c.W) :
      (c.safe m ss t).testBit (atRay r c.L t)=true := by
    apply avoid_bit (by unfold atRay;omega)
    intro s e b
    exact g (h.hit u (silent s e) v w b)
  have p (t : Nat) (b : t≤c.T) :
      2*((c.T:Int)-t)+1≤r t+c.L-t ∧ r t+c.L-t<c.W ∧
        (c.reached m ss t).testBit (atRay r c.L t)=true := by
    induction t with
    | zero =>
      refine ⟨by omega,by omega,?_⟩
      rw [reached,Nat.testBit_and,a _ (by omega) (by omega),Nat.testBit_xor,
        Plan.Packed.ones_bit,Plan.Packed.ones_bit,decide_eq_true (by unfold atRay;omega),
        decide_eq_false (by unfold atRay;omega)]
      rfl
    | succ t ih =>
      obtain ⟨j,k,w⟩ := ih (by omega)
      have := path t
      refine ⟨by omega,by omega,?_⟩
      rw [reached,Nat.testBit_and,a _ (by omega) (by omega),Bool.and_true]
      exact spread_ok (by unfold atRay;omega) (by unfold atRay;omega) w
  have v := (p c.T (Nat.le_refl _)).2.2
  rw [cert,Nat.zero_testBit] at v
  contradiction

end Middle
end Rule30.Transit.Film
