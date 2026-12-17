import Rule30.PentaTollSwiftWakePulseRail

/-!
Let p be the half-period of a lower digit. Two levels above
it, the register flips after 4p ticks. Therefore the four drive
bits at spacing p have odd parity for at least one starting
phase in every interval of p ticks.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
open Carrier ZeroReturn Ring
set_option Elab.async false
set_option maxHeartbeats 2100000

def four (f : Nat → Bool) (t p : Nat) :=
  f t ^^ f (t+p) ^^ f (t+2*p) ^^ f (t+3*p)

variable {x : Row} {c : State} (b : Bank x c) {i t : Nat}

theorem step4 (l : (b.cell i).tick≤t) (p : Nat) :
    four (b.read i) (t+1) p=(four (b.drive i) t p ^^ four (b.read i) t p) := by
  rw [four,four,four,show t+1+p=t+p+1 by omega,
    show t+1+2*p=t+2*p+1 by omega,show t+1+3*p=t+3*p+1 by omega]
  repeat rw [b.update _ _ (by omega)]
  simp only [Bool.xor_assoc,Bool.xor_left_comm,Bool.xor_comm]

theorem quadruple (i : Nat) : gap (i+2)=4*gap i := by
  rw [double (i+1),double i];omega

theorem odd (l : (b.cell (i+2)).tick≤t) :
    ∃ u,t≤u ∧ u<t+gap i ∧ four (b.drive (i+2)) u (gap i)=true := by
  apply Classical.byContradiction
  intro bad
  have same (n : Nat) (v : n≤gap i) :
      four (b.read (i+2)) (t+n) (gap i)=four (b.read (i+2)) t (gap i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : four (b.drive (i+2)) (t+n) (gap i)=false :=
        Bool.eq_false_iff.mpr (fun g => bad ⟨_,by omega,by omega,g⟩)
      rw [←Nat.add_assoc,step4 b (by omega),e,Bool.false_xor,ih (by omega)]
  have a := same (gap i) (by omega)
  rw [four,four,show t+gap i+gap i=t+2*gap i by omega,
    show t+gap i+2*gap i=t+3*gap i by omega,
    show t+gap i+3*gap i=t+4*gap i by omega,←quadruple i,show gap (i+2)=5*2^(i+2) by rfl,b.flip _ _ l] at a
  exact (show ∀ a b c d : Bool,(b ^^ c ^^ d ^^ !a)≠(a ^^ b ^^ c ^^ d) by decide) _ _ _ _ a

def evaluate (u v w a b : Bool) := ((a ^^ u) && (b ^^ v)) ^^ w

theorem uniquePattern (a b d x y z r : Bool) (h : (x ^^ y ^^ z ^^ r)=true) :
    ∃ u v w : Bool, x=evaluate u v w a b ∧ y=evaluate u v w (!a) d ∧
      z=evaluate u v w a (!b) ∧ r=evaluate u v w (!a) (!d) := by
  revert h
  decide +revert +kernel

def Pattern (i t : Nat) (u v w : Bool) := ∀ m : Nat,
  let s := t+gap i*m
  b.drive (i+2) s=evaluate u v w (b.read i s) (b.read (i+1) s)

theorem pattern (l : (b.cell (i+2)).tick≤t)
    (h : four (b.drive (i+2)) t (gap i)=true) :
    ∃ u v w : Bool, Pattern b i t u v w := by
  have p := Nat.le_trans (b.ordered (show i<i+2 by omega)).2.2 l
  have q := Nat.le_trans (b.ordered (show i+1<i+2 by omega)).2.2 l
  let d := gap i
  have lower (s : Nat) (r : t≤s) : b.read i (s+d)=(!b.read i s) := b.flip _ _ (by omega)
  have mid (s : Nat) (r : t≤s) : b.read (i+1) (s+2*d)=(!b.read (i+1) s) := by
    rw [show 2*d=gap (i+1) by rw [double];unfold d;omega,gap,b.flip _ _ (by omega)]
  have upper (s : Nat) (r : t≤s) : b.drive (i+2) (s+4*d)=b.drive (i+2) s := by
    rw [show 4*d=gap (i+2) by rw [quadruple],b.same _ _ (by omega)]
  obtain ⟨u,v,w,a,b1,b2,b3⟩ := uniquePattern (b.read i t) (b.read (i+1) t)
    (b.read (i+1) (t+d)) _ _ _ _ h
  refine ⟨u,v,w,?_⟩
  have base (m : Nat) (k : m<4) :
      b.drive (i+2) (t+d*m)=evaluate u v w (b.read i (t+d*m)) (b.read (i+1) (t+d*m)) := by
    rcases (show m=0 ∨ m=1 ∨ m=2 ∨ m=3 by omega) with rfl|rfl|rfl|rfl
    · exact a
    · rw [Nat.mul_one,lower _ (by omega)]
      exact b1
    · rw [Nat.mul_comm d 2,mid _ (by omega),show t+2*d=t+d+d by omega,lower _ (by omega),
        lower _ (by omega),Bool.not_not,show t+d+d=t+2*d by omega]
      exact b2
    rw [Nat.mul_comm d 3,show t+3*d=t+d+2*d by omega,mid _ (by omega),
      show t+d+2*d=t+d+d+d by omega,lower _ (by omega),lower _ (by omega),
      lower _ (by omega),Bool.not_not,show t+d+d+d=t+3*d by omega]
    exact b3
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases k : m<4
    · exact base m k
    have r := ih (m-4) (by omega)
    let s := t+d*(m-4)
    have e : t+gap i*m=s+4*d := by
      unfold s d
      conv => lhs;rw [show m=m-4+4 by omega,Nat.mul_add]
      omega
    dsimp only
    have v : t≤s := Nat.le_add_right _ _
    rw [e,upper s v,show s+4*d=s+2*d+2*d by omega,mid _ (by omega),mid _ v,
      Bool.not_not,show s+2*d+2*d=s+d+d+d+d by omega,lower _ (by omega),
      lower _ (by omega),lower _ (by omega),lower _ v,Bool.not_not,Bool.not_not]
    exact r

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Pulse
