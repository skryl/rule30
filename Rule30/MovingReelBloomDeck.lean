import Rule30.MovingReelBloomBank

/-!
Install every enabled binary lane. The exact row is normalized by
one eleven-tick return on an even-length halving.
-/
namespace Rule30.MovingReel.Bloom
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track (thin thin_length)
open Recast (lane)
open Gauge (base)
open Rotor.Front.Pair.Compass.Queue.Flare (bit lit)

def layer (u : Word) (i : Nat) (y : Row) :=
  if u.length.testBit i then bank (lane u i) y else push false y

def deck (u : Word) : Nat → Nat → Row
  | _,0 => base
  | i,n+1 => layer u i (deck u (i+1) n)

def row (u : Word) := deck u 0 (u.length.log2+1)
def rest (u : Word) (h : Nat) := deck u (h+1) (u.length.log2-h)

variable {u : Word} {i h n : Nat}

theorem secure (u : Word) (i n : Nat) : Safe (deck u i n) := by
  induction n generalizing i with
  | zero => exact safe
  | succ n ih =>
    rw [deck,layer]
    split
    · exact bankSafe _ (ih _)
    exact (ih _).field [false]

theorem bounded (u : Word) (i n : Nat) :
    Patch (deck u i n) (Recast.pack u 0 i n).length := by
  induction n generalizing i with
  | zero => exact basis
  | succ n ih =>
    rw [deck,layer,Recast.pack,List.length_append,Recast.block]
    split
    · apply (bankPatch _ (ih _)).expand
      rw [List.length_cons,Recast.record,List.length_append,List.length_map,List.length_singleton]
      omega
    apply ((ih _).push false).expand
    rw [List.length_singleton];omega

theorem finite (u : Word) (j : Int) (l : j<west (u.length+3*(u.length.log2+1)) ∨ -40<j) :
    row u j=bit (246+j) :=
  exterior (secure _ _ _) ((bounded _ _ _).expand (Recast.budget u 0)) l

theorem shift (e : u.length%2=0) (i n : Nat) :
    deck u (i+1) n=deck (thin u) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [deck,deck,layer,layer,show (thin u).length=u.length/2 by rw [thin_length];omega,
      Nat.testBit_div_two,Recast.field,ih]

theorem even (p : 0<u.length) (e : u.length%2=0) :
    run (row u) 11=row (thin u) ∧ ∀k≤11,¬lit (run (row u) k) := by
  have m : (thin u).length=u.length/2 := by rw [thin_length];omega
  have b : u.length.log2=(thin u).length.log2+1 := by
    rw [m,Nat.log2,if_pos (by omega)]
  rw [row,row,b,deck,shift e,layer,Nat.mod_two_eq_zero_iff_testBit_zero.mp e,if_neg (by decide)]
  exact ⟨gap (secure _ _ _).clear,fun _ w=>Ready.dark (b:=false) (.inl rfl) w⟩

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
      gap (secure _ _ _).clear,show i+(n+1)=i+1+n by omega]
    refine ⟨d.1,?_⟩
    intro t l
    by_cases g : t<11
    · exact Ready.dark (b:=false) (.inl rfl) (Nat.le_of_lt g)
    rw [show t=11+(t-11) by omega,run_add,gap (secure _ _ _).clear]
    exact d.2 _ (by omega)

theorem arrival (e : u.length%2^(h+1)=2^h) :
    run (row u) (11*h)=bank (lane u h) (rest u h) ∧
    ∀t<11*h,¬lit (run (row u) t) := by
  have q := Ballot.enough e
  rw [row,show u.length.log2+1=h+(u.length.log2-h+1) by omega]
  have f := skip e (i:=0) (n:=h) (by omega) (u.length.log2-h+1)
  rw [Nat.zero_add,deck.eq_2 u h,layer,Ballot.digits e (Nat.le_refl _),if_pos (by simp)] at f
  exact f

end Rule30.MovingReel.Bloom
