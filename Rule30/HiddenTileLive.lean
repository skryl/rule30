import Rule30.HiddenTileTurnTrit

/-! A single live bit becomes the keep switch of a new
command. Its data site is independent of that bit. The gate
therefore reads or ignores the data under generated control. -/
namespace Rule30.HiddenTile.Live
open Ruler (frame)
open Restart (under realized)
open Turn (Command Prefix Present)

def packet (a : Command) : Nat :=
  match a.keep, a.flip with
  | false, false => 0x877f5ad9da9d43e2019ed4d8e7502e58c6c62
  | false, true  => 0x877c0f89c5ac6a66a5f5b958e7502e58c6c62
  | true, false  => 0x30dbb86d9da9d43e2019ed4d8e7502e58c6c62
  | true, true   => 0x30db91300f3ac6a66a5f5b958e7502e58c6c62

def generated (a : Command) (b : Bool) : Command := ⟨b,a.flip⟩
def phase (t : Nat) : Nat := (0xe60ce >>> (2*t))%4

def start (a : Command) (b : Bool) : Prefix := (152,2^151*b.toNat+packet a)
def word (a : Command) (b : Bool) := 2^137*a.keep.toNat+Turn.packet (generated a b)

def check (w : Nat) : Nat → Prefix → Bool
  | 0, s => decide (138≤s.1 ∧ s.2%2^138=w)
  | n+1, s => decide (2≤s.1 ∧ s.2%4=phase (9-n)) && check w n (Turn.grow s)

theorem small (a : Command) : packet a<2^151 := by
  obtain ⟨k,f⟩ := a
  cases k <;> cases f <;> decide

theorem checked : ∀ k f b, check (word ⟨k,f⟩ b) 10 (start ⟨k,f⟩ b)=true := by decide +kernel

theorem action (a : Command) (b : Bool) : (generated a b).action a.keep=a.action b := by
  simp only [Turn.Command.action,generated,Bool.and_comm]

def paint (j : Int) (a : Command) (y : Row) : Row := fun i =>
  if i<j-151 then under phase (j-141) 10 (Turn.paint (j-4) a y) i
  else (packet a).testBit (i-(j-151)).toNat

def Ready (x : Row) (j : Int) (b : Bool) (a : Command) (y : Row) :=
  x j=b ∧ ∀ i<j, x i=paint j a y i

variable {x y : Row} {j : Int} {b : Bool} {a : Command} {u : Prefix} {t n w : Nat}

theorem Ready.packet (h : Ready x j b a y) : Strip x (j-151) 151 (Live.packet a) := by
  intro i hi
  rw [h.2 _ (by omega),paint,if_neg (by omega),show (j-151+↑i-(j-151)).toNat=i by omega]

theorem Ready.begin (h : Ready x j b a y) : Present x (j-151) 0 (start a b) := by
  have q : Strip x j 1 b.toNat := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,h.1]
    cases b <;> decide
  unfold Present
  rw [Ruler.origin]
  exact Pace.join (l:=151) h.packet q (small a)

theorem transfer (p : Present x j t u) (g : check w n u=true) (z : t+n=10) :
    (∀ s, t≤s → s<10 → Strip (frame x s) j 2 (phase s)) ∧
    Strip (frame x 10) j 138 w := by
  induction n generalizing t u with
  | zero =>
    rw [check,decide_eq_true_eq] at g
    refine ⟨fun _ _ _ => False.elim (by omega),?_⟩
    rw [show 10=t by omega]
    exact (show Strip (frame x t) j _ _ from p).trim g.1 g.2
  | succ n ih =>
    rw [check,Bool.and_eq_true,decide_eq_true_eq] at g
    obtain ⟨q,r⟩ := ih p.next g.2 (by omega)
    refine ⟨?_,r⟩
    intro s lo hi
    by_cases k : s=t
    · rw [k];rw [show 9-n=t by omega] at g
      exact (show Strip (frame x t) j _ _ from p).trim g.1.1 g.1.2
    exact q _ (by omega) hi

theorem Ready.reached (h : Ready x j b a y) :
    (∀ t, t<10 → Strip (frame x t) (j-151) 2 (phase t)) ∧
    Strip (run x 10) (j-141) 138 (word a b) := by
  have q := transfer h.begin (checked a.keep a.flip b) rfl
  refine ⟨fun _ => q.1 _ (by omega),?_⟩
  have g := Buffer.location q.2
  rwa [show j-151+↑(10:Nat)=j-141 by omega] at g

end Rule30.HiddenTile.Live
