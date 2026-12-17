import Rule30.PentaTollSwiftBootSoloRecurrence

/-! A concrete twelve-instruction CM2 loop. The direction changes
exactly at the zero reports. Positive transfers take two source
steps. The two turnarounds take five and seven steps respectively,
with no external choice of which instruction is next. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer.Alternating
open Down (q zero)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def program : Two.CM.Table :=
  [.incY,.decX 0,.incX,.incX,.incY,.incX,.decY 5,.incX,.incY,.incY,.incY,.decY 0]
def stage (rev : Bool) (a b : Nat) : Two.CM.State :=
  if rev then ⟨5,b,a⟩ else ⟨0,a,b⟩
def cost (rev : Bool) := if rev then 7 else 5
def orient : Nat → Bool
  | 0 => false
  | n+1 => !(orient n)
def count (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count b n + (cost (orient n) + 2*(b+4*n+2))
def source (b : Nat) := iterateSource (Two.CM.next program) (stage false 0 b)

theorem pair (rev : Bool) (a b : Nat) :
    iterateSource (Two.CM.next program) (stage rev (a+1) b) 2=stage rev a (b+1) := by
  cases rev <;> rfl

theorem flip (rev : Bool) (b : Nat) :
    iterateSource (Two.CM.next program) (stage rev 0 b) (cost rev)=stage (!rev) (b+2) 2 := by
  cases rev <;> rfl

theorem sweep (rev : Bool) (a b k : Nat) (l : k≤a) :
    iterateSource (Two.CM.next program) (stage rev a b) (2*k)=stage rev (a-k) (b+k) := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [show 2*(k+1)=2+2*k by omega,Two.Quotient.compose,pair,
        ih a (b+1) (by omega),Nat.succ_sub_succ_eq_sub,show b+1+k=b+(k+1) by omega]

theorem reach (b n : Nat) :
    source b (count b n)=stage (orient n) 0 (b+4*n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [source] at ih ⊢
    rw [count,Two.Quotient.compose,ih,Two.Quotient.compose,flip,sweep _ _ _ _ (by omega),
      Nat.sub_self,orient,show 2+(b+4*n+2)=b+4*(n+1) by omega]

theorem between (b n k : Nat) (l : k≤b+4*n+2) :
    source b (count b n+(cost (orient n)+2*k))=
      stage (!(orient n)) (b+4*n+2-k) (2+k) := by
  have u := reach b n
  rw [source] at u ⊢
  rw [Two.Quotient.compose,u,Two.Quotient.compose,flip,sweep _ _ _ _ l]

theorem unbounded (b n : Nat) :
    n≤count b n ∧ n≤(source b (count b n)).x+(source b (count b n)).y := by
  constructor
  · induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => rw [count];omega
  rw [reach,stage]
  split <;> dsimp only <;> omega

def encode (s : Two.CM.State) :=
  if s.pc=5 then word s.y s.x else word s.x s.y

theorem encoded (r : Bool) (a b : Nat) : encode (stage r a b)=word a b := by
  cases r <;> rfl

variable {x : Row} {b n : Nat}

theorem atZero (h : Live x) (v : Valid x 0 (word 0 b) (date b n)) :
    pending x 0 (word 0 b) (date b n)=encode (source b (count b n)) := by
  rw [reach,encoded]
  exact (atDate h (Down.initial _) v).2

theorem inside (h : Live x) (v : Infinite x b) (n k : Nat) (l : k≤b+4*n+2) :
    let c := b+4*n
    pending x 0 (word 0 b) (date b n+((c+8)+width (c+2) 2*k))=
      encode (source b (count b n+(cost (orient n)+2*k))) := by
  let c := b+4*n
  have u := v.prefix (date b n+((c+8)+duration (c+2) 2))
  rw [split] at u
  obtain ⟨g,r⟩ := atDate h (Down.initial _) u.1
  have f := u.2
  rw [r,split] at f
  obtain ⟨t,_,w⟩ := turnaround h g f.1
  have p := f.2
  rw [w] at p
  have q : Ordered x (0+date b n+(c+8)) (c+2) 2 := p
  dsimp only
  rw [compose,r,compose,w,between b n k l,encoded]
  exact q.snapshot h t k l

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Transfer.Alternating
