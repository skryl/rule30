import Rule30.BobbinRelayBankFourReplay

/-!
Raw outputs and repeated responses for any certified four-state record.
The physical tap and its dates are independent of the payload bits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Deck
open Pulse
set_option Elab.async false

def Prefix (w : Deck) (x : Row) (n : Nat) :=
  ∀ j, j < port w (n+1) → x j=program w (n+1) j

theorem established (w : Deck) {n N : Nat} (len : n < N) : Prefix w (program w N) n :=
  same _ len

theorem infinite (w : Deck) (n : Nat) : Prefix w (feed w) n := take _ _

theorem Prefix.shrink {w : Deck} {x : Row} {m n : Nat} (h : Prefix w x n) (le : m ≤ n) :
    Prefix w x m := by
  intro j hj
  have late := mono w (show m+1 ≤ n+1 by omega)
  rw [h _ (by omega)]
  exact same _ (show m+1 ≤ n+1 by omega) j hj

theorem Prefix.local {w : Deck} {x : Row} {n t : Nat} (h : Prefix w x n)
    {j : Int} (rt : j ≤ port w n) (early : t ≤ 2*span n) :
    cell x t j=cell (program w (n+1)) t j := by
  apply light_cone
  intro k _ hi
  exact h _ (by rw [port]; have := long n;omega)

theorem Prefix.repeated {w : Deck} {x : Row} {n t : Nat} (h : Prefix w x n)
    {j : Int} (lo : 0 ≤ j) (rt : j ≤ port w n) (early : t ≤ span n) :
    cell x (span n+t) j=cell x t j := by
  have blank : Blank (program w (n+1)) (↑(depth n)) := by
    intro k l
    have := (shape w n).1
    have := (w n).bounds.2
    unfold depth at l
    exact beyond _ _ _ (by omega)
  have p := periodic blank t 0 j (by omega)
  rw [h.local rt (by omega),h.local rt (by omega),Nat.add_comm (span n) t]
  simpa only [delay,Nat.add_zero,span] using p

structure Pins (x : Row) (t : Nat) (p : Int) (s : State) : Prop where
  sent : cell x t p=s.2
  onlyFirst : cell x t (p-1)=(s.1 && !s.2)
  nor : cell x t (p-2)=(!(s.1 || s.2))
  parity : cell x t (p-3)=(s.1 ^^ s.2)
  both : cell x t (p-4)=(s.1 && s.2)
  stored : cell x (t+3) p=s.1

theorem lowPins (w : Deck) {i n : Nat} (pos : 0 < i) (le : i ≤ n) :
    Pins (program w (n+1)) (date n) (port w i) (answer w i n) := by
  have r := transfer w n i (n-i) (by omega)
  rw [show n-i+1=n+1-i by omega] at r
  change _ = incoming (answer w i n) at r
  have e (k : Nat) (h : k ≤ 4) :
      atRay (program w (n+1)) (date n) (port w i-k)=
        sweep 0 k (incoming (answer w i n)) := by
    have empty (u : Nat) (l : u < k) :
        program w (n+1) (port w i-k+u) = (0:Nat).testBit u := by
      cases i with
      | zero => omega
      | succ i =>
        have gap : port w (i+1)=port w i+(w i).width+6*(span i:Int) := rfl
        have := long i
        simpa using free w (show i < n+1 by omega) (port w (i+1)-k+u)
          (by omega) (by omega)
    rw [sectionRun (return4 _ _) (by have := (shape w i).2;omega) empty,
      show port w i-k+(k:Int)=port w i by omega]
    exact congrArg (sweep 0 k) r
  obtain ⟨h0,h1,h2,h3,h4,h5⟩ := Bus.table (answer w i n).1 (answer w i n).2
  exact ⟨(Bus.low r).trans h0,(Bus.low (e 1 (by decide))).trans h1,
    (Bus.low (e 2 (by decide))).trans h2,(Bus.low (e 3 (by decide))).trans h3,
    (Bus.low (e 4 (by decide))).trans h4,(Bus.high r).trans h5⟩

theorem Prefix.pins {w : Deck} {x : Row} {i n : Nat} (h : Prefix w x n)
    (pos : 0 < i) (le : i ≤ n) :
    Pins x (date n) (port w i) (answer w i n) := by
  have rt := mono w le
  have len := long n
  have e := lowPins w pos le
  constructor
  · exact (h.local (by omega) (by unfold date;omega)).trans e.sent
  · exact (h.local (by omega) (by unfold date;omega)).trans e.onlyFirst
  · exact (h.local (by omega) (by unfold date;omega)).trans e.nor
  · exact (h.local (by omega) (by unfold date;omega)).trans e.parity
  · exact (h.local (by omega) (by unfold date;omega)).trans e.both
  · exact (h.local (by omega) (by unfold date;omega)).trans e.stored

theorem Prefix.gates {w : Deck} {x : Row} {i j n : Nat} (h : Prefix w x n)
    (pos : 0 < i) (le : i ≤ j) (lt : j ≤ n) :
    Pins x (Bus.event n j) (port w i) (answer w i j) := by
  have rt := mono w (Nat.le_trans le lt)
  have lo := (shape w i).2
  have len := long n
  have early := Bus.dates lt
  have e := (h.shrink lt).pins pos le
  unfold Bus.event
  constructor
  · exact (h.repeated (by omega) (by omega) (by unfold date at *;omega)).trans e.sent
  · exact (h.repeated (by omega) (by omega) (by unfold date at *;omega)).trans e.onlyFirst
  · exact (h.repeated (by omega) (by omega) (by unfold date at *;omega)).trans e.nor
  · exact (h.repeated (by omega) (by omega) (by unfold date at *;omega)).trans e.parity
  · exact (h.repeated (by omega) (by omega) (by unfold date at *;omega)).trans e.both
  · rw [Nat.add_assoc]
    exact (h.repeated (by omega) (by omega) (by unfold date at *;omega)).trans e.stored

theorem Prefix.tap {w : Deck} {x : Row} {n : Nat} (h : Prefix w x n) :
    cell x (date n) 3=(answer w 0 n).2 := by
  have c := congrArg Prod.snd (capture w x (Nat.zero_le n) h)
  simpa only [raw,bits,port] using c

theorem Prefix.tape {w : Deck} {x : Row} {n i : Nat} (h : Prefix w x n) (le : i ≤ n) :
    run x (Bus.event n i) (3+↑(Bus.event n i)) = (answer w 0 i).2 := by
  have l := Bus.dates le
  exact (h.repeated (j:=3) (by decide) (by have := (shape w n).2;omega)
    (show date i ≤ span n by unfold date at *;omega)).trans (h.shrink le).tap

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Four.Deck
