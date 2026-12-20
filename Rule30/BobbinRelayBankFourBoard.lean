import Rule30.BobbinRelayBankFourGap

/-!
The sampling times depend only on the number of records. A record
can implement any certified four-state transition. Port placement
depends only on the sequence of record widths.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Bank.Four
open Pulse
set_option Elab.async false

def limit : Nat → Nat
  | 0 => 3
  | n+1 => limit n + 46 + 6*2^(limit n+46)

def depth (n : Nat) := limit n+46
def span (n : Nat) := 2^(depth n)
def date (n : Nat) := span n - 4

theorem long (n : Nat) : 46 ≤ span n := by
  have h : depth n < 2^(depth n) := Nat.lt_two_pow_self
  unfold span depth at *
  omega

theorem later (n : Nat) : date n < date (n+1) := by
  have b : depth n + 1 ≤ depth (n+1) := by
    unfold depth
    rw [limit]
    omega
  have d := Nat.pow_le_pow_right (by decide : 0 < 2) b
  rw [Nat.pow_succ] at d
  have := long n
  unfold date span at *
  omega


structure Tile where
  width : Nat
  code : Nat
  action : State → State
  start : State
  bounds : 1 ≤ width ∧ width ≤ 46
  applies : ∀ s : State,
    sweep code width (incoming s) = incoming (action s) ∧
    sweep code width idle = incoming (action start)

abbrev Deck := Nat → Tile

namespace Deck

def port (w : Deck) : Nat → Int
  | 0 => 3
  | n+1 => port w n + (w n).width + 6*(span n : Int)

theorem shape (w : Deck) (n : Nat) :
    port w n ≤ limit n ∧ (↑n:Int)+3 ≤ port w n := by
  induction n with
  | zero => simp [port,limit]
  | succ n ih =>
    have := (w n).bounds
    have hspan : (0:Int) ≤ ↑(span n) := Int.ofNat_nonneg _
    rw [port,limit]
    unfold span depth at hspan ⊢
    omega

theorem stable (w v : Deck) (h : ∀ i, (w i).width=(v i).width) (n : Nat) :
    port w n = port v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [port,port,ih,h]

theorem sep (w : Deck) (n : Nat) :
    port w n + (w n).width + 3 < port w (n+1) ∧
    port w n + 2*(date n : Int) < port w (n+1) := by
  have := long n
  unfold date
  rw [port]
  omega

theorem mono (w : Deck) {i j : Nat} (h : i ≤ j) : port w i ≤ port w j := by
  induction h with
  | refl => exact Int.le_refl _
  | @step m _ ih =>
    change port w i ≤ port w (m+1)
    have := (sep w m).1
    omega

def card (q : Tile) (k : Int) :=
  if 0 ≤ k ∧ k < q.width then q.code.testBit k.toNat else false

def program (w : Deck) : Nat → Row
  | 0 => fun _ => false
  | n+1 => fun j =>
    if port w n ≤ j then card (w n) (j-port w n) else program w n j

def feed (w : Deck) : Row := fun j => program w (j.toNat+1) j

theorem same (w : Deck) {n N : Nat} (le : n ≤ N) (j : Int) (h : j < port w n) :
    program w N j = program w n j := by
  induction le with
  | refl => rfl
  | @step m l ih =>
    simp only [program,if_neg (show ¬ port w m ≤ j by have := mono w l; omega),ih]

theorem take (w : Deck) (n : Nat) (j : Int) (h : j < port w n) :
    feed w j = program w n j := by
  unfold feed
  rcases Nat.le_total n (j.toNat+1) with l|l
  · exact same _ l _ h
  exact (same _ l _ (by have := (shape w (j.toNat+1)).2; omega)).symm

theorem clear (w : Deck) (n : Nat) (j : Int) (h : j < 3) : program w n j=false :=
  same w (Nat.zero_le n) j h

theorem beyond (w : Deck) (n : Nat) : ∀ j : Int,
    port w n + (w n).width ≤ j → program w (n+1) j=false := by
  intro j hj
  simp only [program,if_pos (show port w n ≤ j by omega),card,
    if_neg (show ¬(0 ≤ j-port w n ∧ j-port w n < (w n).width) by omega)]

theorem return4 (w : Deck) (n : Nat) :
    Returned (program w (n+1)) (date n) := by
  have free : Blank (program w (n+1)) (↑(depth n)) := by
    intro j hj
    have := (shape w n).1
    have := ((w n).bounds).2
    unfold depth at hj
    exact beyond _ _ _ (by omega)
  intro j hj
  have p := periodic free 0 0 j (by omega)
  have e : date n+4=0+delay (depth n) 0 := by
    have := long n
    unfold delay date
    rw [Nat.add_zero,Nat.zero_add]
    change _=span n
    omega
  rw [e,p,start]

theorem placed (w : Deck) {i N : Nat} (le : i < N) (j : Int)
    (lo : port w i ≤ j) (hi : j < port w (i+1)) :
    program w N j = card (w i) (j-port w i) := by
  rw [same w le j hi]
  simp only [program,if_pos lo]

theorem stone (w : Deck) {i N : Nat} (le : i < N) (k : Nat) (h : k < (w i).width) :
    program w N (port w i+k) = (w i).code.testBit k := by
  rw [placed w le _ (by omega) (by have := (sep w i).1; omega),card,
    show port w i+k-port w i=k by omega,if_pos (by omega)]
  simp

theorem free (w : Deck) {i N : Nat} (le : i < N) (k : Int)
    (lo : port w i + (w i).width ≤ k) (hi : k < port w (i+1)) :
    program w N k = false := by
  rw [placed w le _ (by omega) hi,card,if_neg (by omega)]

theorem leading (w : Deck) {i N : Nat} (le : i < N) (k : Int)
    (lo : port w i-3 ≤ k) (hi : k < port w i) : program w N k = false := by
  cases i with
  | zero => exact clear w N _ hi
  | succ i => exact free w (show i < N by omega) k (by have := (sep w i).1; omega) hi


def scan (w : Deck) (i : Nat) : Nat → State
  | 0 => (false,false)
  | d+1 => (w i).action (if d=0 then (w i).start else scan w (i+1) d)

theorem advance (w : Deck) (i d : Nat) (init : (w i).start=(false,false)) :
    scan w i (d+1) = (w i).action (scan w (i+1) d) := by
  cases d with
  | zero => simp [scan,init]
  | succ d => simp [scan.eq_2]

def answer (w : Deck) (i n : Nat) := scan w i (n+1-i)

def raw (x : Row) (w : Deck) (i n : Nat) : State :=
  (cell x (date n) (port w i-3),cell x (date n) (port w i))

def read (x : Row) (w : Deck) (i n : Nat) := bits (raw x w i n)

theorem transfer (w : Deck) (n : Nat) (i d : Nat) (sum : i+d=n) :
    atRay (program w (n+1)) (date n) (port w i) =
      incoming (scan w i (d+1)) := by
  have h := return4 w n
  have lo (k : Nat) : 0 ≤ port w k := by have := (shape w k).2; omega
  induction d generalizing i with
  | zero =>
    simp only [Nat.add_zero] at sum
    subst i
    rw [sectionRun h (lo n) (stone w (Nat.lt_succ_self n)),vacant (beyond w n),scan,if_pos rfl]
    exact ((w n).applies (false,false)).2
  | succ d ih =>
    have endpt : port w i + (w i).width + 6*(span i:Int) = port w (i+1) := rfl
    have run : atRay (program w (n+1)) (date n) (port w i+(w i).width) =
        incoming (scan w (i+1) (d+1)) := by
      apply relay (d:=span i) h (by have := lo i; omega)
      · intro k l r
        rw [endpt] at r
        exact free w (show i < n+1 by omega) k l r
      rw [endpt]
      exact ih (i+1) (by omega)
    rw [sectionRun h (lo i) (stone w (show i<n+1 by omega)),run,scan.eq_2 w i,if_neg (Nat.succ_ne_zero _)]
    exact ((w i).applies _).1

theorem simultaneous (w : Deck) {n i : Nat} (le : i ≤ n) :
    raw (program w (n+1)) w i n = bits (answer w i n) := by
  have r := transfer w n i (n-i) (by omega)
  rw [answer,show n+1-i=n-i+1 by omega]
  exact readPair (return4 _ _) (by have := (shape w i).2; omega)
    (leading w (show i < n+1 by omega)) r

theorem capture (w : Deck) (x : Row) {i n : Nat} (le : i ≤ n)
    (e : ∀ j, j < port w (n+1) → x j=program w (n+1) j) :
    raw x w i n = bits (answer w i n) := by
  have c (j : Int) (l : j ≤ port w n) :
      cell x (date n) j = cell (program w (n+1)) (date n) j :=
    light_cone (fun k _ hk => e k (by have := (sep w n).2; omega))
  rw [← simultaneous w le,raw,raw,c _ (by have := mono w le; omega),c _ (mono w le)]

theorem finite (w : Deck) {i n N : Nat} (le : i ≤ n) (lt : n < N) :
    read (program w N) w i n = answer w i n := by
  rw [read,capture w _ le (same w lt),unpack]

theorem forever (w : Deck) {i n : Nat} (le : i ≤ n) :
    read (feed w) w i n = answer w i n := by
  rw [read,capture w _ le (take w _),unpack]


theorem patch (w v : Deck) (k : Nat) (widths : ∀ i, (w i).width=(v i).width)
    (tail : ∀ i ≥ k, w i = v i) :
    (∀ i, port w i = port v i) ∧
    ∀ j, j < 3 ∨ port w k ≤ j → feed w j = feed v j := by
  have eq := stable w v widths
  refine ⟨eq,fun j hj => ?_⟩
  rcases hj with lo|hi
  · exact (clear _ _ _ lo).trans (clear _ _ _ lo).symm
  have m : k ≤ j.toNat+1 := by have := (shape w k).2; omega
  suffices p : ∀ N ≥ k, program w N j = program v N j by
    exact p _ m
  intro N h
  induction h with
  | refl =>
    have clearAt (u : Deck) (n : Nat) (l : port u n ≤ j) :
        program u n j = false := by
      cases n with
      | zero => rfl
      | succ n => exact beyond _ _ _ (by have := (sep u n).1; omega)
    rw [clearAt _ _ hi,clearAt _ _ (by rw [←eq]; exact hi)]
  | @step n l ih =>
    simp only [program,eq n,tail _ l,ih]

end Deck

end Rule30.ForwardLoom.Bobbin.Relay.Bank.Four
