import Rule30.MovingReelHornBank

/-!
Install an active bank for every one in the original register length.
Every zero advances exactly one gap, including before the first bank.
-/
namespace Rule30.MovingReel.Horn
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track (thin thin_length)
open Recast (lane)
open Gauge (base)
open Sieve (push)
open Bloom (Patch west)
open Rotor.Front.Pair.Compass.Queue.Flare (bit lit)

def layer (u : Word) (i : Nat) (y : Row) :=
  if u.length.testBit i then bank (lane u i) y else push none y

def deck (u : Word) : Nat → Nat → Row
  | _,0 => base
  | i,n+1 => layer u i (deck u (i+1) n)

def row (u : Word) := deck u 0 (u.length.log2+1)
def rest (u : Word) (h : Nat) := deck u (h+1) (u.length.log2-h)

variable {u : Word} {i h n : Nat}

theorem secure (u : Word) (i n : Nat) : Fresh (deck u i n) := by
  induction n generalizing i with
  | zero => exact fresh
  | succ n ih =>
    rw [deck,layer]
    split
    · exact stored _ (ih _)
    exact (ih _).field 0 [false]

theorem cost (u : Word) (i n : Nat) :
    Patch (deck u i n) ((Recast.pack u 0 i n).length + 9*n) := by
  induction n generalizing i with
  | zero => exact Bloom.basis
  | succ n ih =>
    rw [deck,layer,Recast.pack,List.length_append,Recast.block]
    split
    · apply (support _ (secure _ _ _) (ih _)).expand
      rw [List.length_cons,Recast.record,List.length_append,List.length_map,List.length_singleton]
      omega
    apply (Sieve.back none (secure _ _ _).opened.1 (ih _)).expand
    rw [List.length_singleton];omega

theorem finite (u : Word) (j : Int) (l : j<west (u.length+12*(u.length.log2+1)) ∨ -17<j) :
    row u j=bit (246+j) := by
  rcases l with l|l
  · have d := Recast.budget u 0
    unfold Recast.deck at d
    apply (cost u 0 (u.length.log2+1)).expand (m:=u.length+12*(u.length.log2+1)) (by omega) _ l
  rw [row,(secure _ _ _).opened.top l,base,
    Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.periodic]
  exact Rotor.Front.Pair.Compass.Queue.Flare.same (by omega)

theorem shift (e : u.length%2=0) (i n : Nat) :
    deck u (i+1) n=deck (thin u) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [deck,deck,layer,layer,show (thin u).length=u.length/2 by rw [thin_length];omega,
      Nat.testBit_div_two,Recast.field,ih]

theorem gap (u : Word) (i n : Nat) :
    run (push none (deck u i n)) 11=deck u i n :=
  blank (secure _ _ _).opened.1 (secure _ _ _).opened.2

theorem dark {z : Row} (a : Fresh z) (k : Nat) (l : k<11) : ¬lit (run (push none z) k) :=
  Live.dark (w:=[false]) (n:=0) (.inl rfl) a.opened l

theorem even (p : 0<u.length) (e : u.length%2=0) :
    run (row u) 11=row (thin u) ∧ ∀k<11,¬lit (run (row u) k) := by
  have m : (thin u).length=u.length/2 := by rw [thin_length];omega
  have b : u.length.log2=(thin u).length.log2+1 := by
    rw [m,Nat.log2,if_pos (by omega)]
  rw [row,row,b,deck,shift e,layer,Nat.mod_two_eq_zero_iff_testBit_zero.mp e,if_neg (by decide)]
  exact ⟨gap _ _ _,dark (secure _ _ _)⟩

theorem skip (e : u.length%2^(h+1)=2^h) (m : i+n≤h) (k : Nat) :
    run (deck u i (n+k)) (11*n)=deck u (i+n) k ∧
    ∀t<11*n,¬lit (run (deck u i (n+k)) t) := by
  induction n generalizing i with
  | zero => simp [run]
  | succ n ih =>
    have w : u.length.testBit i=false := by
      rw [Ballot.digits e (by omega),decide_eq_false (by omega)]
    have d := ih (i:=i+1) (by omega)
    rw [Nat.succ_add,deck,layer,w,if_neg (by decide),Nat.mul_succ,Nat.add_comm (11*n) 11,run_add,
      gap,show i+(n+1)=i+1+n by omega]
    refine ⟨d.1,?_⟩
    intro t l
    by_cases g : t<11
    · exact dark (secure _ _ _) _ g
    rw [show t=11+(t-11) by omega,run_add,gap]
    exact d.2 _ (by omega)

theorem arrival (e : u.length%2^(h+1)=2^h) :
    run (row u) (11*h)=bank (lane u h) (rest u h) ∧
    ∀t<11*h,¬lit (run (row u) t) := by
  have q := Ballot.enough e
  rw [row,show u.length.log2+1=h+(u.length.log2-h+1) by omega]
  have f := skip e (i:=0) (n:=h) (by omega) (u.length.log2-h+1)
  rw [Nat.zero_add,deck.eq_2 u h,layer,Ballot.digits e (Nat.le_refl _),if_pos (by simp)] at f
  exact f

end Rule30.MovingReel.Horn
