import Rule30.DoubleRelayBitsLive

/-!
The extra opcode positions are just the nontrivial odd binary
prefixes of the input difference. Each one carries a fresh digit.
Only the live selector accumulates their successive XORs.
-/
namespace Rule30.Two.RelayBits
open RelayAlt (odd)
open Choice (center)
open Choice.Index (tag)
open Feedback.Wall

theorem numbered (d h : Nat) (l : 0<h) (u : h≤2*d) :
    Prefix d (number h d) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rw [number]
    split
    · exact .first (by omega)
    exact .deeper (ih _ (by omega) (by omega))

theorem marker (h p : Nat) :
    Stage.mask (.send h p)=true ↔ 1<h ∧ h%2=1 ∧ Prefix ((h+p)/3) h := by
  let d := (h+p)/3
  change Stage.mask (.send h p)=true ↔ 1<h ∧ h%2=1 ∧ Prefix d h
  rw [Stage.mask,Stage.decode,Stage.locate]
  constructor
  · intro v
    by_cases z : h=0
    · simp [z,Stage.turn] at v
    by_cases b : 2*d<h
    · change 2*((h+p)/3)<h at b
      simp [z,b,Stage.turn] at v
    have q := numbered d h (by omega) (by omega)
    generalize e : number h d=w at q
    unfold d at e b
    rw [e,if_neg z,if_neg b] at v
    split at v
    · unfold Stage.entry at v;split at v <;> simp [Stage.turn] at v
    split at v
    · split at v
      · simp [Stage.turn] at v
      split at v <;> simp [Stage.turn] at v
    split at v
    · simp [Stage.turn] at v
    cases t : (h-2*(w/2)-1)/2 with
    | succ r => rw [t] at v;simp [Stage.turn] at v
    | zero =>
      cases t0 : (4*(w/2)+1-h)/2 with
      | zero => rw [t,t0] at v;contradiction
      | succ r =>
        have e0 : h=w := by
          have a : 2*(w/2)<h := by
            have j : ∀ m : Nat, 0<h → 2*(number h m/2)<h := by
              intro m hl
              induction m using Nat.strongRecOn with
              | ind m ih =>
                rw [number]
                split
                · omega
                exact ih _ (by omega)
            have k := j ((h+p)/3) (by omega)
            rw [e] at k;exact k
          omega
        exact ⟨by omega,by omega,e0.symm ▸ q⟩
  rintro ⟨a,b,q⟩
  have k := q.bounds
  have j := q.read (h:=h) (by omega) (by omega)
  unfold d at j k
  rw [j,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    show (h-2*(h/2)-1)/2=0 by omega,show (4*(h/2)+1-h)/2=h/2-1+1 by omega]
  rfl

/-- s n is the first demanded X-zero bit and s 0 the last.
The low digit records a change between adjacent demands. -/
def code (s : Nat → Bool) : Nat → Nat
  | 0 => 1
  | n+1 => 2*code s n+(if s (n+1) ^^ s n then 1 else 0)

theorem width (s : Nat → Bool) (n : Nat) :
    2^n≤code s n ∧ code s n<2^(n+1) := by
  induction n with
  | zero => rw [code];decide
  | succ n ih =>
    rw [code,Nat.pow_succ 2 (n+1),Nat.pow_succ 2 n]
    cases s (n+1) ^^ s n <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem positive (s : Nat → Bool) (n : Nat) : 0<code s n :=
  Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (width s n).1

theorem half (s : Nat → Bool) (n : Nat) : code s (n+1)/2=code s n := by
  rw [code];cases s (n+1) ^^ s n <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem earlier (s : Nat → Bool) (n i : Nat) (h : i≤n) :
    Prefix (code s n) (code s i) := by
  induction n with
  | zero => rw [show i=0 by omega];exact .first (positive _ _)
  | succ n ih =>
    by_cases k : i=n+1
    · subst i;exact .first (positive _ _)
    apply Prefix.deeper;rw [half];exact ih (by omega)

theorem parity_code (s : Nat → Bool) (n : Nat) :
    parity (code s n)=(s n ^^ s 0) := by
  induction n with
  | zero => rw [code,one,Bool.xor_self]
  | succ n ih =>
    rw [code]
    cases h : s (n+1) ^^ s n
    · rw [if_neg (by decide),Nat.add_zero,even,ih]
      cases hn : s (n+1) <;> cases ht : s n <;> simp_all
    rw [if_pos rfl,unequal _ (positive _ _),ih]
    cases hn : s (n+1) <;> cases ht : s n <;> cases s 0 <;> simp_all

def x (s : Nat → Bool) (n p : Nat) := if s n then p+code s n else p
def y (s : Nat → Bool) (n p : Nat) := if s n then p else p+code s n

theorem difference (s : Nat → Bool) (n p : Nat) :
    gap (x s n p) (y s n p)=code s n := by
  unfold x y gap;split <;> omega

theorem outcome (s : Nat → Bool) (n p : Nat) (g : Bool) :
    result (x s n p) (y s n p) g=s 0 := by
  have k := positive s n
  rw [result,Stage.final,Stage.side,Stage.magnitude,difference,parity_code]
  unfold x y
  cases s n <;> cases s 0 <;> simp [show p≠p+code s n by omega,
    show p+code s n≠p by omega,show ¬p+code s n<p by omega,show p<p+code s n by omega]

theorem prescribed (s : Nat → Bool) (n p : Nat) (g : Bool)
    (b : Nat) (hb : tag (extent (x s n p) (y s n p))+
      ↑(1040*slots (x s n p) (y s n p)+8:Nat)≤b) :
    let a := x s n p
    let d := y s n p
    let z := install a d g
    (∀ i≤n, let w := code s i
            let t := 1040*(slots a d-2*w)+4
            let c := center (2*w) (padding a d)
            current (run z t) b=some (branch w (s i)) ∧
            run z t (c+72)=s i ∧ run z t (c+74)=s i) ∧
    (∀ t, detector.fires (run z t) ↔ t=13*extent a d+4 ∧ s 0=false) := by
  constructor
  · intro i l
    have u := repeated (x s n p) (y s n p) (code s i) g
      (by rw [difference];exact earlier s n i l) b hb
    have h : lane (x s n p) (y s n p) g (code s i)=s i := by
      rw [lane,outcome,parity_code]
      cases s i <;> cases s 0 <;> rfl
    rw [h] at u;exact u
  intro t
  have r := pulse (x s n p) (y s n p) g t
  rw [launch,outcome] at r;exact r

end Rule30.Two.RelayBits
