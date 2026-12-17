import Rule30.PentaTollSwiftWakeCountMarker

/-!
On the half-adder rows, four fixed copies of one spatial test
report the first zero of four successive decrements. Every copy
requires the same word and a high zero flag 37 cells east. There
is no phase information or appointment time in the detector.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder.Count
open Carrier
set_option Elab.async false
set_option maxHeartbeats 1700000

def detector (x : Row) (i : Int) := tag x i=110 ∧ x (i+37)=true

def signal (x : Row) := ∃ k : Fin 4,detector x (port k.val)

def Fires (x : Nat → Row) (t : Nat) :=
  (∀ r,r<t → ¬signal (x r)) ∧ signal (x t)

theorem component (n k t s : Nat) (b c f : Bool) (u : k<4) (l : 610<s)
    (p : s+3<first n) (v : t≤date n) :
    detector (actual n b c (test s f) t) (port k) ↔
      t=hit n k ∧ k=value b (c ^^ f) := by
  rw [detector,pulse _ _ _ _ _ _ u v]
  by_cases e : t=hit n k
  · rw [e,actual,show port k+37+↑(hit n k)-↑(offset n)=117 by
      unfold port hit first offset;omega,zero n k s b c f u l p]
  simp [e]

theorem unique (n t s : Nat) (b c f : Bool) (l : 610<s) (p : s+3<first n) (v : t≤date n) :
    signal (actual n b c (test s f) t) ↔ t=hit n (value b (c ^^ f)) := by
  constructor
  · rintro ⟨k,g⟩
    obtain ⟨a,d⟩ := (component _ _ _ _ _ _ _ k.isLt l p v).mp g
    rwa [d] at a
  have h : value b (c ^^ f)<4 := (show ∀ b c : Bool,value b c<4 by decide) _ _
  exact fun e => ⟨⟨_,h⟩,(component _ _ _ _ _ _ _ h l p v).mpr ⟨e,rfl⟩⟩

theorem driven (n s : Nat) (b c f : Bool) (l : 610<s) (p : s+3<first n) :
    Fires (actual n b c (test s f)) (hit n (value b (c ^^ f))) := by
  have h : value b (c ^^ f)<4 := (show ∀ b c : Bool,value b c<4 by decide) _ _
  have r : hit n (value b (c ^^ f))≤date n := by unfold hit first date;omega
  exact ⟨fun i a z => Nat.ne_of_lt a ((unique _ _ _ _ _ _ l p (by omega)).mp z),
    (unique _ _ _ _ _ _ l p r).mpr rfl⟩

theorem alarm (n : Nat) (b c : Bool) :
    Fires (run (board n b c)) (748+40*n+5*value b c) := by
  have v := driven n 611 b c false (by decide) (by unfold first;omega)
  rw [original _ _ _ _ rfl rfl,Bool.xor_false] at v
  exact v

theorem comparison (n s : Nat) (b c : Bool) (l : 610<s) (p : s+3<first n) :
    let x := actual n b c (test s true)
    let old := hit n (value b c)
    let new := hit n (value b (!c))
    Fires x new ∧ ¬signal (x old) ∧
      ((c=false ∧ new=old+10) ∨ (c=true ∧ old=new+10)) := by
  have g := driven n s b c true l p
  rw [Bool.xor_true] at g
  have a : hit n (value b c)≤date n := by
    have h := (show ∀ b c : Bool,value b c<4 by decide) b c
    unfold hit first date;omega
  refine ⟨g,?_,?_⟩
  · rw [unique n _ s b c true l p a,Bool.xor_true]
    cases c <;> simp [hit,value,Bool.toNat] <;> omega
  cases c <;> simp [hit,value,Bool.toNat] <;> omega

theorem all (n : Nat) (b c : Bool) :
    reg (ray (input b c)) (beat 0)=value b c ∧
    (∀ m,Step (ray (input b c)) (beat m)) ∧
    (∀ m,(reg (ray (input b c)) (beat m)+m)%4=value b c) ∧
    Nonempty (Ring.Bank (input b c) (clock 16 20)) ∧
    Fires (run (board n b c)) (hit n (value b c)) :=
  ⟨initial b c,ordinary b c,invariant b c,bank b c,alarm n b c⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Bell.Adder.Count
