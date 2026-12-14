import Rule30.QuickLifetimeRun

/-!
Two fixed boundary commands convert respectively pulse and no-pulse
into either polarity of the perpetual register. Only 31 bits of
the received word are used. There are no reports during steering.
-/
namespace Rule30.Quick.Seven.Life
open Jump (read)
open Repeater (OptionIndex payload)
open Lifetime (Witness states)
open Decade (Schedule Matches)

def control (s : Bool) : Schedule := fun j =>
  ((if s then 0xbfe1b0 else (0xbf5400:Nat)).testBit j,
   (if s then 0x3cdf else (0x247ff:Nat)).testBit j)
def select (s : Bool) (x : Nat) := Decade.word x (control s) 24
def limit (p : Bool) : Nat := if p then 0x35a52ae3 else 0x6a21d443
def index (s p : Bool) := if read s p then 47 else if s then 59 else 78

private theorem sufficient : ∀ p : Bool, ∀ i : OptionIndex,
    (payload p i)%2^31=limit p := by decide +kernel

abbrev Muted (x : Nat) := x%128≠106 ∧ x%256≠45

theorem muted {x y : Nat} (h : Agree x y 8) (a : Muted y) : Muted x := by
  have g : x%256=y%256 := Twenty.equal_mod h
  have e : x%128=y%128 := by omega
  rw [Muted,g,e];exact a

abbrev Check (s p : Bool) :=
  (∀ t : Fin 24,
    Matches (control s t.val) (Decade.word (limit p) (control s) t.val) ∧
    Muted (Decade.word (limit p) (control s) t.val)) ∧
  16≤Twenty.depth (limit p) (control s) 31 24 ∧
  Witness (states (read s p) 0) (select s (limit p)) (index s p) 0 ∧
  (select s (limit p)).testBit 8=read s p

set_option maxRecDepth 3000 in
private theorem checked : ∀ s p : Bool, Check s p := by decide +kernel

theorem steer {x : Nat} {i : OptionIndex} {p : Bool} (h : Agree x (payload p i) 37) (s : Bool) :
    Decade.Accepts x (control s) 24 ∧
    (∀ t, t<24 → Muted (Decade.word x (control s) t)) ∧
    Lifetime.Ready (read s p) (select s x) ∧ (select s x).testBit 8=read s p := by
  have b : Agree x (limit p) 31 := by
    intro j l
    rw [←sufficient p i,←Agree.truncate (payload p i) 31 j l,h j (by omega)]
  have a := checked s p
  have equal (t : Nat) (l : t<24) :
      Agree (Decade.word x (control s) t) (Decade.word (limit p) (control s) t) 8 :=
    Decade.agree (control s) (fun _ z => b _ (by omega))
  have y : Agree (select s x) (select s (limit p)) 16 :=
    fun j l => Twenty.track b (control s) 24 j (Nat.lt_of_lt_of_le l a.2.1)
  refine ⟨?_,?_,⟨⟨_,a.2.2.1.1⟩,(Twenty.equal_mod y).trans a.2.2.1.2⟩,?_⟩
  · intro t l
    rw [Matches,equal t l 0 (by decide)]
    exact (a.1 ⟨t,l⟩).1
  · intro t l
    exact muted (equal t l) (a.1 ⟨t,l⟩).2
  exact (y 8 (by decide)).trans a.2.2.2

end Rule30.Quick.Seven.Life
