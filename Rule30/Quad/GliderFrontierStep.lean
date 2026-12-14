import Rule30.Quad.GliderFrontier

/-! Inductive step for an unrestricted exterior behind a correlated
fringe. A proposed mask is accepted only when it covers the image of
every allowed word and implies the claimed extension. -/
namespace Rule30.Quad.Glider.Frontier
open Ruler Packet Plan.Packed
open Center.Masks (full full_bit)
open Center.Reverse (word short)

structure Reach (x : Row) (j : Int) (d n a s : Nat) : Prop where
  known : Has x j n a
  extra : s.testBit (word x (j+n) d)=true

def check (d n a s c u : Nat) :=
  let bound := permit d u (a.testBit (n-2)) (a.testBit (n-2+1))
  decide (2≤n) && decide (c≤d) && ((s &&& bound) == s) &&
    (trim d (update 1 a >>> (n-2)) u c).1

def next (d n a c u : Nat) :=
  fill d c (trim d (update 1 a >>> (n-2)) u c).2

variable {x : Row} {j : Int} {d n a s c u : Nat}

theorem begin (d : Nat) (h : Has x j n a) : Reach x j d n a (full d) :=
  ⟨h,by rw [full_bit,decide_eq_true (short ..)]⟩

theorem advance (h : Reach x j d n a s) (ok : check d n a s c u=true) :
    Reach (frame x 1) j d (n-2+c) (update 1 a) (next d n a c u) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨lo,small⟩,sub⟩,accept⟩ := ok
  let z := j+↑(n-2:Nat)
  have hit := congrArg (fun k => Nat.testBit k (word x (j+n) d)) sub
  simp only [Nat.testBit_and,h.extra,Bool.true_and] at hit
  rw [h.known _ (by omega),h.known _ (by omega),
    show j+↑(n-2+1:Nat)=z+1 by unfold z;omega,show j+n=z+2 by unfold z;omega] at hit
  change (permit d u (x z) (x (z+1))).testBit (word x (z+2) d)=true at hit
  rw [permit_bit] at hit
  obtain ⟨band,tail⟩ := trimmed hit small accept
  constructor
  · intro i hi
    by_cases e : i<n-2
    · exact after h.known 1 (m:=n-2) (by omega) i e
    have k := band (i-(n-2)) (by omega)
    rw [Nat.testBit_shiftRight,show n-2+(i-(n-2))=i by omega] at k
    rw [k]
    congr 1
    unfold z
    omega
  rw [show j+↑(n-2+c:Nat)=z+↑c by unfold z;omega]
  exact filled small tail

/-- One hexadecimal digit for the number of promotions, followed
by 2^d bits for the proposed output set. Low entries come first. -/
def count (w : Nat) := w &&& 15
def mask (d w : Nat) := (w >>> 4) &&& full d

def walk (m b d : Nat) (p n a s w : Nat) : Nat → Bool
  | 0 => decide (m≤n) && agree m a b
  | t+1 =>
    let c := count w
    let u := mask d w
    check d n a s c u && agree 2 a (rail p) &&
      walk m b d (p+1) (n-2+c) (update 1 a) (next d n a c u) (w >>> (4+2^d)) t

theorem walked {t w p m b : Nat} (h : Reach x j d n a s)
    (ok : walk m b d p n a s w t=true) :
    Quiet x j p t ∧ Has (frame x t) j m b := by
  induction t generalizing x n a s w p with
  | zero =>
    rw [walk,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [origin]
    exact ⟨fun _ lt => by omega,h.known.replace ok.1 ok.2⟩
  | succ t ih =>
    simp only [walk,Bool.and_eq_true] at ok
    have tail := ih (advance h ok.1.1) ok.2
    have hd := ok.1.1
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hd
    have pre : Quiet x j p 1 := by
      intro i hi
      rw [show i=0 by omega,origin,Nat.add_zero]
      exact h.known.replace hd.1.1.1 ok.1.2
    rw [show t+1=1+t by omega,add]
    exact ⟨pre.append tail.1,tail.2⟩

end Rule30.Quad.Glider.Frontier
