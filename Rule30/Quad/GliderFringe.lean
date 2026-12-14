import Rule30.Quad.GliderCone

/-!
Light-cone bounds with a correlated six-ray fringe. The known part
has width n. A 64-bit mask describes admissible six-bit words at
j+n through j+n+5, and everything farther right is unrestricted.
Each tick promotes c new bits when all admissible words agree there.
The outgoing mask must contain every possible shifted fringe,
including all ways of filling the c trailing places.
-/
namespace Rule30.Quad.Glider.Fringe
open Packet Plan.Packed Ruler

structure Reach (x : Row) (j : Int) (n a s : Nat) : Prop where
  known : Has x j n a
  extra : ∃ v : Fin 64,Has x (j+n) 6 v.val ∧ s.testBit v.val=true

def free (c : Nat) := ones 64 / ones (2^(6-c))

def spread (c z : Nat) := free c <<< ((z >>> c) &&& ones (6-c))

def trial (v m : Nat) := update 1 (join 1 2 m v)

def all (m b s c r : Nat) : Nat → Bool
  | 0 => true
  | v+1 =>
    (if s.testBit v then
      let z := trial v m
      agree c z b && (spread c z &&& r == spread c z)
    else true) && all m b s c r v

def check (n a s c r : Nat) :=
  decide (2≤n) && decide (c≤6) &&
    all (a >>> (n-2)) (update 1 a >>> (n-2)) s c r 64

variable {n a s r v m b c z : Nat} {x : Row} {j : Int}

private theorem freeCheck (k : Fin 7) (u : Fin 64) :
    (free k.val).testBit (u.val-(u.val &&& ones (6-k.val)))=true := by
  decide +revert +kernel

theorem nextBit {u : Fin 64} (small : c≤6)
    (eq : (u.val &&& ones (6-c))=((z >>> c) &&& ones (6-c)))
    (sub : (spread c z &&& r)=spread c z) : r.testBit u.val=true := by
  have a : (spread c z).testBit u.val=true := by
    rw [spread,←eq,Nat.testBit_shiftLeft,decide_eq_true (show u.val≥u.val &&& ones (6-c)
      from Nat.and_le_left),Bool.true_and]
    exact freeCheck ⟨c,by omega⟩ u
  have h := congrArg (fun i => Nat.testBit i u.val) sub
  simpa only [Nat.testBit_and,a,Bool.true_and] using h

theorem tested {count : Nat} (ok : all m b s c r count=true) (lt : v<count)
    (h : s.testBit v=true) :
    agree c (trial v m) b=true ∧ (spread c (trial v m) &&& r)=spread c (trial v m) := by
  induction count with
  | zero => omega
  | succ count ih =>
    rw [all,Bool.and_eq_true] at ok
    by_cases e : v=count
    · subst count
      simpa only [h,if_true,Bool.and_eq_true,beq_iff_eq] using ok.1
    exact ih ok.2 (by omega)

private theorem observe (x : Row) (j : Int) : ∃ v : Fin 64,Has x j 6 v.val := by
  let f (i : Nat) := x (j+i)
  refine ⟨⟨pack f 6,pack_lt f 6⟩,?_⟩
  intro i hi
  simp [pack_bit,hi,f]

theorem begin (h : Has x j n a) : Reach x j n a (ones 64) := by
  obtain ⟨v,k⟩ := observe x (j+n)
  exact ⟨h,v,k,by simp [v.isLt]⟩

theorem advance (h : Reach x j n a s) (ok : check n a s c r=true) :
    Reach (frame x 1) j (n-2+c) (update 1 a) r := by
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨lo,small⟩,test⟩ := ok
  obtain ⟨v,hv,active⟩ := h.extra
  have core : Has (frame x 1) j (n-2) (update 1 a) := after h.known 1 (by omega)
  have tail : Has x (j+↑(n-2:Nat)) 2 (a >>> (n-2)) := by
    intro i hi
    rw [Nat.testBit_shiftRight,h.known _ (by omega)]
    congr 1;omega
  rw [show j+n=j+↑(n-2:Nat)+2 by omega] at hv
  let z := trial v.val (a >>> (n-2))
  have band : Has (frame x 1) (j+↑(n-2:Nat)) 6 z := after (tail.append hv) 1 (by decide)
  obtain ⟨eq,sub⟩ := tested test v.isLt active
  have more := band.replace small eq
  constructor
  · intro i hi
    by_cases e : i<n-2
    · exact core i e
    have y := more (i-(n-2)) (by omega)
    rw [Nat.testBit_shiftRight,show n-2+(i-(n-2))=i by omega] at y
    rw [y];congr 1;omega
  obtain ⟨u,hu⟩ := observe (frame x 1) (j+↑(n-2+c:Nat))
  refine ⟨u,hu,nextBit (z:=z) small ?_ sub⟩
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases e : i<6-c
  · rw [Nat.testBit_and,Nat.testBit_and,hu _ (by omega),
      Nat.testBit_shiftRight,band _ (by omega)]
    congr 2;omega
  simp [e]


/-- One 17-digit hex entry per tick, least significant first.
The low digit is the promotion count and the next 16 digits
are the outgoing fringe mask. -/
def promotions (w : Nat) := w &&& 15
def mask (w : Nat) := (w >>> 4) &&& ones 64

def walk (m b : Nat) (p n a s w : Nat) : Nat → Bool
  | 0 => decide (m≤n) && agree m a b
  | t+1 =>
    check n a s (promotions w) (mask w) && agree 2 a (rail p) &&
      walk m b (p+1) (n-2+promotions w) (update 1 a) (mask w) (w >>> 68) t

theorem walked {t w p : Nat} (h : Reach x j n a s) (ok : walk m b p n a s w t=true) :
    Quiet x j p t ∧ Has (frame x t) j m b := by
  induction t generalizing x n a s w p with
  | zero =>
    rw [walk,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [origin]
    exact ⟨fun _ lt => by omega,h.known.replace ok.1 ok.2⟩
  | succ t ih =>
    rw [walk,Bool.and_eq_true,Bool.and_eq_true] at ok
    have part := ih (advance h ok.1.1) ok.2
    have ok1 := ok.1.1
    rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok1
    have pre : Quiet x j p 1 := by
      intro i hi
      rw [show i=0 by omega,origin,Nat.add_zero]
      exact h.known.replace ok1.1.1 ok.1.2
    rw [show t+1=1+t by omega,add]
    exact ⟨pre.append part.1,part.2⟩

end Rule30.Quad.Glider.Fringe
