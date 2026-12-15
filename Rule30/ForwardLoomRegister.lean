import Rule30.ForwardLoomRegisterMask
import Rule30.CenterEdge

/-! The register and the sampled input are ordinary cells. No
knowledge of the higher continuation is needed for the update. -/
namespace Rule30.ForwardLoom.Register
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit words_equal)
open Center.Reverse (word short)

def Ready (x : Row) (n : Nat) :=
  Base x (site n) 47 ∧ word x (site n) 11=632

def state (x : Row) (n : Nat) := word x (site n) 13 / 2048

def sample (x : Row) (n : Nat) :=
  let a := site n+13
  letter (x a) (run x 4 a) (run x 5 a) (run x 7 a) (run x 10 a)

def request (x : Row) (n : Nat) := send (state x n) (sample x n)

def Call (x : Row) (n : Nat) :=
  Base x (site n) 47 ∧ word x (site n) 11=376

variable {x : Row} {n k u v s : Nat}

theorem clip (x : Row) (a : Int) (b : k≤u) :
    word x a u%2^k=word x a k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases h : i<k
  · rw [decide_eq_true h,Bool.true_and,word_bit _ _ h,word_bit _ _ (by omega)]
  rw [decide_eq_false h,Bool.false_and]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

theorem Ready.armed (h : Ready x n) : Armed x (site n) :=
  ⟨h.1,by rw [←clip _ _ (by decide : 4≤11),h.2]⟩

theorem Call.armed (h : Call x n) : Armed x (site n) :=
  ⟨h.1,by rw [←clip _ _ (by decide : 4≤11),h.2]⟩

theorem bits (x : Row) (n : Nat) :
    state x n=word x (site n+11) 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<2
  · rw [state,show 2048=2^11 by decide,Nat.testBit_div_two_pow,word_bit _ _ h,
      word_bit _ _ (by omega)]
    congr 1
    omega
  have e : state x n<4 := by
    have z : word x (site n) 13<8192 := short ..
    dsimp [state]
    omega
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le e
    (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (show 2≤i by omega))),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
      (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem agrees (h : Armed x (site n)) (b : s≤11) (a : k+s<24) :
    run x s (site n+↑k)=(Rounds.walk (word x (site n) 24) s).testBit k := by
  let y := word x (site n) 24
  have p := Rounds.armed n (y:=y) ((clip _ _ (by decide : 4≤24)).trans h.2)
  rw [←Rounds.path p (Rounds.initial n y) b k]
  apply light_cone
  intro j _ hi
  by_cases u : j<site n
  · rw [h.1 _ u,p.1 _ u]
  obtain ⟨i,rfl⟩ : ∃ i : Nat,j=site n+↑i := ⟨(j-site n).toNat,by omega⟩
  rw [Rounds.initial n y i,word_bit _ _ (by omega)]

theorem words (h : Armed x (site n)) (a : k≤13) :
    word (run x 11) (site n) k=Rounds.cycle (word x (site n) 24)%2^k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases u : i<k
  · rw [decide_eq_true u,Bool.true_and,word_bit _ _ u]
    exact agrees h (by omega) (by omega)
  rw [decide_eq_false u,Bool.false_and]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (short ..)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem observed (h : Ready x n) : sample x n=packed (word x (site n) 24) := by
  rw [sample,packed]
  congr 1
  · exact agrees (k:=13) h.armed (by decide : 0≤11) (by decide)
  all_goals exact agrees (k:=13) h.armed (by decide) (by decide)

theorem changed (h : Ready x n) :
    (request x n → Call (run x 11) n) ∧
    (¬request x n → Ready (run x 11) n ∧
      state (run x 11) n=update (state x n) (sample x n)) := by
  let y := word x (site n) 24
  have z : y%2048=632 := (clip x _ (by decide : 11≤24)).trans h.2
  have e : y<16777216 := short ..
  have f : y=632+2048*(y/2048) := by omega
  have g : state x n=y/2048%4 := by
    have r := clip x (site n) (by decide : 13≤24)
    rw [show 2^13=(8192:Nat) by decide] at r
    rw [state]
    omega
  have c := checked (i:=y/2048) (by omega)
  dsimp only at c
  rw [←f,←g,←observed h,output] at c
  have q := (h.armed.prefix 11 (by decide)).1.phase (r:=47) (by decide)
  constructor
  · intro u
    unfold request at u
    rw [if_pos u,if_pos u] at c
    exact ⟨q,(words h.armed (by decide : 11≤13)).trans c⟩
  intro u
  unfold request at u
  rw [if_neg u,if_neg u] at c
  have v := (words h.armed (by decide : 13≤13)).trans c
  refine ⟨⟨q,?_⟩,?_⟩
  · rw [←clip _ _ (by decide : 11≤13),v]
    omega
  rw [state,v]
  omega

end Rule30.ForwardLoom.Register
