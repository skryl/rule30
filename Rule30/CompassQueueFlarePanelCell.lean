import Rule30.CompassQueueFlareCutPanel
import Rule30.CompassBellCrestRibbon

/-! A period in the Ribbon carries its two original bits.
Independent copies, one of them inverted on odd periods, ensure
every nonstandard pair sends the required ten-bit wave. -/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Panel
open Queue.Flare
open Queue.Flare.Cut (PulseAt profile travelFrom packedWord)
open Relay (anchor listen interval)
open Center.Reverse (word)
open Packet (Has evolve)

def odd (k : Nat) := decide (k%2=1)
def patch (p b c : Bool) (j : Int) :=
  if j=12 then b else
  if j=13 ∨ j=17 ∨ (p=true ∧ (j=14 ∨ j=15)) then c else
  if p=true ∧ j=16 then !b else bit (47+j)

def Cell (x : Row) (a : Int) (p b c : Bool) :=
  ∀ i<a+32,x i=patch p b c (i-a)

theorem clean (p : Bool) (j : Int) : patch p false true j=bit (47+j) := by
  unfold patch
  split
  · subst j;decide
  split
  · rename_i h
    rcases h with rfl|rfl|⟨_,rfl|rfl⟩ <;> decide
  split
  · rename_i h
    rw [h.2];decide
  rfl

private def packed (p b c : Bool) :=
  (Queue.Flare.Cut.packet false true) ^^^
    (if b then if p then 2^34+2^38 else 2^34 else 0) ^^^
    (if c then 0 else if p then 2^35+2^36+2^37+2^39 else 2^35+2^39)

private theorem valid : ∀ p b c : Bool,∀ i : Fin 54,
    (packed p b c).testBit i.val=patch p b c (-22+↑i.val) := by decide +kernel

private theorem values : ∀ p b c : Bool,
    (packed p b c >>> 22)%16=8 ∧
    (evolve (packed p b c) 11 >>> 11)%16=8 ∧
    ((b || !c)=true → (evolve (packed p b c) 22)%1024=
      if p then (if b then 800 else 544) else 320) := by decide +kernel

variable {x : Row} {a : Int} {p b c : Bool} {k : Nat}

private theorem Cell.bits (h : Cell x a p b c) : Has x (a-22) 54 (packed p b c) := by
  intro i l
  rw [h _ (by omega),show a-22+↑i-a= -22+↑i by omega]
  exact valid p b c ⟨i,l⟩

theorem Cell.armed (h : Cell x a p b c) : Armed x a := by
  constructor
  · intro i l
    rw [h _ (by omega),patch,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rw [Cut.chip h.bits (r:=22) (by omega) (by decide)]
  exact (values p b c).1

theorem Cell.profile (h : Cell x a p b c) (e : (b || !c)=true) :
    word (run x 22) a 10=(if p then (if b then 800 else 544) else 320) := by
  have z := h.bits.after 22 (m:=10) (by decide)
  rw [show a-22+↑(22:Nat)=a by omega] at z
  exact (packedWord z).trans ((values p b c).2.2 e)

theorem Cell.onset (h : Cell x a p b c) (e : (b || !c)=true) : onset x a 2 := by
  constructor
  · change word (run x 22) a 4≠8
    rw [←Port.shrink _ _ 10 _ (by decide),h.profile e]
    cases p <;> cases b <;> decide
  intro j l f
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
  · exact f h.armed.2
  apply f
  have q := h.bits.after 11 (m:=32) (by decide)
  rw [Cut.chip q (r:=11) (by omega) (by decide)]
  exact (values p b c).2.1

theorem Cell.report (h : Cell x (anchor k) p b c) (e : (b || !c)=true) :
    first x (40+286*k) := by
  rw [show 40+286*k=11*2+flightTime (11*k) by unfold flightTime;omega]
  exact h.armed.report (h.onset e)

theorem Cell.arrive (h : Cell x (anchor k) (odd k) b c) (e : (b || !c)=true) :
    PulseAt (run x (listen k)) 9 false := by
  have z := h.armed.start (h.onset e)
  rw [Wave,show center (anchor k) 0=anchor k by simp [center]] at z
  have g : Base (run x 22) (anchor k) 47 := z.1
  have p := h.profile e
  by_cases a : k%2=1
  · rw [odd,decide_eq_true a,if_pos rfl] at p
    have u := travelFrom (b:=true) g (by
      cases b
      · exact .inr ⟨rfl,p⟩
      exact .inl p)
    have v := u.flight (11*k-1)
    rw [←run_add,←run_add,(interval k).1,
      show (9:Int)+143*↑k-13-13*↑(11*k-1:Nat)=9 by omega,
      show 22+(26+26*(11*k-1))=listen k by unfold listen;omega,
      decide_eq_false (show (11*k-1)%2≠1 by omega)] at v
    exact v
  rw [odd,decide_eq_false a,if_neg (by decide)] at p
  have u : PulseAt (run x 22) (anchor k) false := ⟨g,p⟩
  have v := u.flight (11*k)
  rw [←run_add,(interval k).1,show 9+143*↑k-13*↑(11*k:Nat)=(9:Int) by omega,
    show 22+26*(11*k)=listen k by unfold listen;omega,
    decide_eq_false (show (11*k)%2≠1 by omega)] at v
  exact v

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Panel
