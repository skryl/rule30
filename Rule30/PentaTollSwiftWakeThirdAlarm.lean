import Rule30.PentaTollSwiftWakeThirdStation

/-!
For every literal pair and every eastern continuation, the
first report is determined by the two inputs and a third,
internally generated digit. Neither its value nor the report
time is supplied to the fixed flag test.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
open Carrier
set_option Elab.async false
set_option maxHeartbeats 2200000

def index (n k : Nat) (b c : Bool) := 168496+8*n+k-Adder.Count.value b c
def deadline (n : Nat) := 17689464+40*n

variable {x : Row} {y : Nat → Row} {b c e : Bool} {t s n k : Nat}

theorem dates (n k : Nat) (b c : Bool) :
    beat (index n k b c)+1=hit n k-delay b c ∧
    deadline n+4<beat (index n k b c) ∧ delay b c≤hit n k ∧
    port k+42+↑(hit n k)-↑(offset n)=842466 := by
  have v := bounded b c
  unfold beat index port offset hit delay deadline at *
  omega

theorem answer (b c e : Bool) : value b c e<8 ∧
    ∀ n,(hit n (value b c e)-delay b c)%20=7 := by
  cases b <;> cases c <;> cases e <;> simp [value,hit,delay,Adder.Count.value,Bool.toNat] <;> omega

theorem Aligned.flag (g : Aligned y e s) (l : s≤deadline n) (q : k<8) (b c : Bool) :
    y (hit n k-delay b c) 842466=true ↔ k=value b c e := by
  obtain ⟨d,p,_⟩ := dates n k b c
  have v := g.state (index n k b c) (by omega)
  have r := size y (beat (index n k b c))
  have u := (answer b c e).1
  rw [←d,(g.turn _ (by omega)).2.2.2]
  simp only [index,value,Adder.Count.value] at v r u ⊢
  omega

theorem selection (w : West (beginAt x b c) y) (a : Initial x b c) (g : Aligned y e s)
    (l : s≤deadline n) (q : k<8) (p : t≤hit n 7) :
    probe (present n x b c y t) (port k) ↔ t=hit n k ∧ k=value b c e := by
  rw [probe,w.marker a _ _ _ p]
  by_cases h : t=hit n k
  · rw [h,present,if_pos (dates n k b c).2.2.1,(dates n k b c).2.2.2,g.flag l q]
    constructor
    · exact fun z => ⟨rfl,z.2⟩
    rintro ⟨_,rfl⟩
    exact ⟨⟨rfl,(answer _ _ _).2 _⟩,rfl⟩
  simp [h]

theorem unique (w : West (beginAt x b c) y) (a : Initial x b c) (g : Aligned y e s)
    (l : s≤deadline n) (p : t≤hit n 7) :
    signal (present n x b c y t) ↔ t=hit n (value b c e) := by
  constructor
  · rintro ⟨k,v⟩
    obtain ⟨d,h⟩ := (selection w a g l k.isLt p).mp v
    rwa [h] at d
  have u := (answer b c e).1
  exact fun h => ⟨⟨_,u⟩,(selection w a g l u p).mpr ⟨h,rfl⟩⟩

theorem first (w : West (beginAt x b c) y) (a : Initial x b c) (g : Aligned y e s)
    (l : s≤deadline n) :
    First (present n x b c y) (hit n (value b c e)) := by
  have p := (answer b c e).1
  have r : hit n (value b c e)≤hit n 7 := by unfold hit;omega
  exact ⟨fun t h z => Nat.ne_of_lt h ((unique w a g l (by omega)).mp z),
    (unique w a g l r).mpr rfl⟩

theorem Initial.alarm (a : Initial x b c) (n : Nat) :
    First (run (board x n)) (hit n (value b c (mode (beginAt x b c)))) := by
  rw [←clean _ _ b c]
  exact first (fun _ _ _ => rfl) a a.transmitted.aligned (by unfold deadline;omega)

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Third
