import Rule30.ForwardLoomCapsuleGate

/-! Every wrong assignment also eliminates every full moving
parse starting with 11, including other proposed addresses or
arbitrarily long remaining tapes. -/
namespace Rule30.ForwardLoom.Capsule
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)
open Fast (Clock precision)

def moving (x : Row) : Row := fun i => x (i+↑(866:Nat))
def marked (n : Nat) (x : Row) :=
  ∃ k w,(reader n true).parse (moving x) k (packet++w)=true

variable {n k v r : Nat} {x : Row} {w : Word} {c : Clock}

theorem trim (a : c.parse x k w=true) (l : r≤precision k w) :
    c.check x (launch k w) r=true := by
  have q : c.check (c.row (c.offset (launch k w) (precision k w)))
      (launch k w) r=true := by
    rw [Clock.test,c.offset_age]
    obtain ⟨m,s⟩ := Nat.pow_dvd_pow 2 l
    rw [s,Nat.mul_assoc,Nat.add_mul_mod_self_left]
  rw [Clock.parse,Clock.check,c.band] at a
  rw [Clock.check,c.band] at q ⊢
  intro j g u
  have d := Flare.Late.contained c l
  exact (a j (by omega) u).trans (q j g u)

set_option maxRecDepth 16000 in
theorem row433 (n : Nat) :
    (reader n true).row 433=moving (run (board n true) 866) := by
  rw [Clock.row,show (reader n true).P*433=866 from rfl]
  rfl

theorem position (h : intact n x)
    (a : (reader n true).parse (moving x) k (packet++w)=true) : k=3 := by
  let c := reader n true
  have z := trim a (show 4≤precision k (packet++w) by simp [packet,precision];omega)
  have b : c.check (c.row 433) (launch k (packet++w)) 4=true := by
    rw [Clock.check,Clock.band] at z ⊢
    intro j l u
    have e : face n+5<j+↑(866:Nat) := by
      change (reader n true).tap 4<j at l
      have f := (aligned n).2
      omega
    unfold c
    rw [row433]
    exact (h _ (Or.inr e)).symm.trans (z j l u)
  rw [Clock.test] at b
  change 440%16=launch k (packet++w)%16 at b
  by_cases g : 4≤k
  · have u : 16∣launch k (packet++w) :=
      Nat.dvd_trans (Nat.pow_dvd_pow 2 g) (Rotor.Front.Pair.Compass.Queue.aligned ..)
    rw [Nat.mod_eq_zero_of_dvd u] at b
    contradiction
  rw [added,show limit k packet=k+6 from rfl,Nat.pow_add] at b
  have u : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases u with rfl|rfl|rfl|rfl <;> try rfl
  all_goals simp [formula,packet,body] at b <;> omega

theorem highOfMark (h : intact n x) (z : marked n x) : high x n := by
  obtain ⟨k,w,a⟩ := z
  have b := position h a
  subst k
  let c := reader n true
  have t : c.check (c.row 433) (launch 3 (packet++w)) 8=true := by
    rw [Clock.test,added]
    change 440%256=(512*body w+440)%256
    omega
  have s := trim a (show 8≤precision 3 (packet++w) by simp [packet,precision];omega)
  rw [Clock.check,Clock.band] at t s
  intro i
  let j := base n+20+↑i.val
  have g : c.tap 8<j := by
    have u := (reader n true).decrease 7
    rw [show 7+1=8 from rfl,tap7] at u
    change (reader n true).tap 8<_
    unfold j
    omega
  have p : j≤c.d := by have l := i.isLt;change base n+20+↑i.val≤base n+34;omega
  have q := (s j g p).trans (t j g p).symm
  unfold c at q
  rw [row433] at q
  change x (j+↑(866:Nat))=run (board n true) 866 (j+↑(866:Nat)) at q
  rw [show j+↑(866:Nat)=face n+↑i.val by unfold j base face pin;omega] at q
  rw [q]
  exact (fresh n true (Nat.le_refl 866)).mpr ⟨rfl,rfl⟩ i

theorem recognize (n : Nat) (h : v<64) : marked n (change n v) ↔ v=63 := by
  constructor
  · intro a
    have e := highOfMark (same n h) a
    have u : ∀i : Fin 6,v.testBit i.val=true := fun i => (value n h i).symm.trans (e i)
    exact (show ∀v : Fin 64,(∀i : Fin 6,v.val.testBit i.val=true) → v.val=63
      by decide +kernel) ⟨v,h⟩ u
  rintro rfl
  rw [untouched]
  exact ⟨3,[],(successor n true _ _).mpr ⟨rfl,rfl⟩⟩

end Rule30.ForwardLoom.Capsule
