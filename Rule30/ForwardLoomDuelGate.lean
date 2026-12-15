import Rule30.CompassQueueFlareProbeCode

/-! A two-sided receiver. The lower ten-site word at coincidence
makes A permanently quiet, B and background loud. -/
namespace Rule30.ForwardLoom.Duel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center.Reverse (word short)
open Center (word_bit)
open Switch (State splitWord)

def enter : State → Nat
  | .first => 49
  | .second => 97
  | .third => 173

def span : State → Nat
  | .first => 7
  | .second => 9
  | .third => 2

def band : State → Nat → Nat
  | .first, 1 => 2^1453+2^3501
  | .first, 2 => 2^1188+2^3236
  | .first, 3 => 2^1982+2^4030
  | .first, 4 => 2^130+2^2178
  | .first, 5 => 2^454+2^2502+2^3526
  | .first, 6 => 2^619+2^1131+2^2667+2^3691
  | .first, 7 => 2^936+2^1704+2^1960+2^2984+2^3752+2^4008
  | .second, 1 => 2^813+2^2861
  | .second, 2 => 2^1508+2^2532+2^3556
  | .second, 3 => 2^1086+2^3134+2^3646
  | .second, 4 => 2^834+2^1602+2^3650
  | .second, 5 => 2^998+2^1382+2^3046+2^3430
  | .second, 6 => 2^1083+2^1339+2^2107+2^3131+2^3387
  | .second, 7 => 2^1480+2^1608+2^3144+2^3528+2^3656
  | .second, 8 => 2^1020+2^1148+2^1788+2^3068+2^3196
  | .second, 9 => 2^519+2^1031+2^1671+2^2055+2^2567+2^3079+2^3719
  | .third, 1 => 2^2637
  | .third, 2 => 2^3060
  | _,_ => 0

set_option maxHeartbeats 2000000 in
private theorem table (b : State) : ∀ j : Fin 9, 0<j.val → j.val<span b →
    Toggle.check (120+39*↑j.val) false 12 (band b j.val) (band b (j.val+1))=true := by
  cases b <;> decide +kernel

def Key (x : Row) (b : State) :=
  Base x 11 114 ∧ word x 11 18=545+1024*enter b

variable {x : Row} {b : State}

private theorem low (a : Base x 11 153) (h : word x 11 6=50) : Base x 17 159 := by
  intro i hi
  by_cases g : i<11
  · rw [a i g]
    apply same;omega
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=11+↑k := ⟨(i-11).toNat,by omega⟩
  rw [←word_bit x 11 (by omega : k<6),h]
  exact (by decide +kernel : ∀ z : Fin 6,
    (50:Nat).testBit z.val=bit (159+(11+↑z.val-17))) ⟨k,by omega⟩

private theorem firstCells (b : State) (c : Bool) :
    let z := Center.driven (545+1024*enter b+2^18*c.toNat) true%2^18
    z%64=50 ∧ (band b 1).testBit (z/64)=true := by
  cases b <;> cases c <;> decide +kernel

theorem Key.start (h : Key x b) : Band (Rule30.step x) 17 159 12 (band b 1) := by
  have a : Base (Rule30.step x) 11 153 :=
    h.1.next (d:=false) (.inr (.inl (by decide +kernel)))
  have f := Center.Masks.word_next x 10 18
  change word (Rule30.step x) 11 18=Center.driven (word x 11 19) (x 10)%2^18 at f
  rw [show x 10=true by rw [h.1 _ (by decide)];decide +kernel,
    show (19:Nat)=18+1 from rfl,splitWord,h.2,
    show word x (11+↑(18:Nat)) 1=(x 29).toNat from by simp [word]] at f
  have g := firstCells b (x 29)
  dsimp only at g
  rw [←f,show (18:Nat)=6+12 from rfl,splitWord] at g
  change (word (Rule30.step x) 11 6+64*word (Rule30.step x) 17 12)%64=50 ∧
    (band b 1).testBit ((word (Rule30.step x) 11 6+64*word (Rule30.step x) 17 12)/64)=true at g
  have s := short (Rule30.step x) 11 6
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt s] at g
  have x₀ := g.1
  rw [g.1,Nat.add_mul_div_left _ _ (by decide),show 50/64=0 by decide,Nat.zero_add] at g
  exact ⟨low a (by omega),g.2⟩

theorem Key.path (h : Key x b) {j : Nat} (l : 0<j) (u : j≤span b) :
    Band (run x j) 17 (120+39*↑j) 12 (band b j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : j=0
    · subst j;exact h.start
    have r : j<9 := by cases b <;> simp [span] at u <;> omega
    have z := (ih (by omega) (by omega)).next
      (Toggle.proof (by decide) (table b ⟨j,r⟩ (show 0<j by omega) (show j<span b by omega)))
    apply z.phase
    rw [show back false=0 from rfl]
    omega

end Rule30.ForwardLoom.Duel
