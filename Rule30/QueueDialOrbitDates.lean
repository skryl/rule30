import Rule30.QueueDialOrbitReceiver

/-! At queue entry, a fresh flash with the low-command color means
exhaustion. For a live word, the first record on or after this
entry is exactly the rear width, including one-symbol queues. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
open Pulse (Word)
open Gong (release)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

local notation "root" => Beacon.code.row []

def answer (p : PairBits) : Option Bool :=
  if p.1 then some true else if p.2 then none else some false

theorem decode (n : Nat) (v : Word) :
    answer (packet root (release (3*n) v))=v.head? := by
  let j := 3*n
  cases v with
  | nil =>
    have g : release j []=2^(j+1)*(2*0+1) := by simp [release,body,Nat.pow_succ]
    rw [packets _ _ _ g,decide_eq_false (by unfold j;omega)];rfl
  | cons b v =>
    cases b
    · have g : release j (false::v)=2^(j+1)*(2*(1+2*body v)+1) := by
        rw [release,body,Nat.pow_succ,Nat.mul_assoc]
        congr 1;simp;omega
      rw [packets _ _ _ g,decide_eq_false (by unfold j;omega),decide_eq_false (by omega)]
      rfl
    have g : release j (true::v)=2^(j+3)*(2*(body v/2)+1) := by
      rw [release,body,Nat.pow_add _ j 3,Nat.mul_assoc,twice]
      congr 1;simp;omega
    rw [packets _ _ _ g,decide_eq_true (by unfold j;omega)]
    rfl

theorem liveBounds (j : Nat) (b : Bool) (v : Word) :
    let a := release j (b::v)
    let r := Pin.span j (b::v)
    r<2*a ∧ a≤r := by
  have a := Beacon.fits (b::v)
  have e := Beacon.doubles (b::v) (by simp)
  have l : body (b::v)+2≤2^(3*(b::v).length) := by
    have y := bounded v
    rw [body,List.length_cons,Nat.mul_succ,Nat.pow_add _ _ 3,show 2^3=8 from rfl]
    cases b <;> simp <;> omega
  dsimp only [release,Pin.span]
  rw [Nat.pow_add,Nat.mul_left_comm 2]
  exact ⟨Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _),Nat.mul_le_mul_left _ l⟩

def first (x : Row) (s r : Nat) :=
  s≤r ∧ record x r ∧ ∀a,s≤a → a<r → ¬record x a

theorem uniqueFirst (x : Row) (s r t : Nat) (f : first x s r) (g : first x s t) : r=t := by
  rcases Nat.lt_trichotomy r t with h|h|h
  · exact False.elim (g.2.2 _ f.1 h f.2.1)
  · exact h
  exact False.elim (f.2.2 _ g.1 h g.2.1)

theorem earliest (s j : Nat) (h : 2^j<2*s) (l : s≤2^j) : first root s (2^j) := by
  refine ⟨l,(records _ (Nat.two_pow_pos _)).mpr ⟨j,rfl⟩,?_⟩
  intro a g f e
  obtain ⟨i,rfl⟩ := (records _ (by omega)).mp e
  have y : i<j := Nat.lt_of_not_ge fun z => Nat.not_le.mpr f (Nat.pow_le_pow_right (by decide) z)
  have q : 2^(i+1)≤2^j := Nat.pow_le_pow_right (by decide) y
  rw [Nat.pow_succ] at q;omega

theorem liveFirst (j : Nat) (b : Bool) (v : Word) :
    first root (release j (b::v)) (Pin.span j (b::v)) :=
  earliest _ _ (liveBounds j b v).1 (liveBounds j b v).2

theorem double (i : Nat) :
    first root (2^i+1) (2^i*2) := by
  have := Nat.two_pow_pos i
  rw [←Nat.pow_succ]
  exact earliest _ _ (by rw [Nat.pow_succ];omega) (by rw [Nat.pow_succ];omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
