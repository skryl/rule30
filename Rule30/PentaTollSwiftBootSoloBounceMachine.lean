import Rule30.PentaTollSwiftBootSoloBounceRun

/-! A six-instruction CM2 program. Its zero branch interchanges
the source and destination counters after incrementing the new
source. The same physical operation takes two receiver turns in
either direction. A finite ordered prefix gives the state after
every completed positive transfer inside the current episode. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def program : Two.CM.Table := [.incY,.decX 0,.incX,.decY 2,.incX,.decX 0]
def stage (rev : Bool) (a b : Nat) : Two.CM.State := if rev then ⟨2,b,a⟩ else ⟨0,a,b⟩
def cost (rev : Bool) := if rev then 4 else 2
def orient : Nat → Bool
  | 0 => false
  | n+1 => !(orient n)
def count (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count b n + (cost (orient n)+2*(b+n+1))
def source (b : Nat) := iterateSource (Two.CM.next program) (stage false 0 b)

theorem pair (rev : Bool) (a b : Nat) :
    iterateSource (Two.CM.next program) (stage rev (a+1) b) 2=stage rev a (b+1) := by
  cases rev <;> rfl

theorem turn (rev : Bool) (b : Nat) :
    iterateSource (Two.CM.next program) (stage rev 0 b) (cost rev)=stage (!rev) (b+1) 0 := by
  cases rev <;> rfl

theorem trace (rev : Bool) (a b k : Nat) (l : k≤a) :
    iterateSource (Two.CM.next program) (stage rev a b) (2*k)=stage rev (a-k) (b+k) := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    cases a with
    | zero => omega
    | succ a =>
      rw [show 2*(k+1)=2+2*k by omega,Two.Quotient.compose,pair,
        ih a (b+1) (by omega),Nat.succ_sub_succ_eq_sub,show b+1+k=b+(k+1) by omega]

theorem reach (b n : Nat) : source b (count b n)=stage (orient n) 0 (b+n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [source] at ih ⊢
    rw [count,Two.Quotient.compose,ih,Two.Quotient.compose,turn,trace _ _ _ _ (by omega),
      Nat.sub_self,orient,Nat.zero_add,show b+n+1=b+(n+1) by omega]

theorem between (b n k : Nat) (l : k≤b+n+1) :
    source b (count b n+(cost (orient n)+2*k))=stage (!(orient n)) (b+n+1-k) k := by
  have u := reach b n
  rw [source] at u ⊢
  rw [Two.Quotient.compose,u,Two.Quotient.compose,turn,trace _ _ _ _ l,Nat.zero_add]

theorem unbounded (b n : Nat) :
    n≤count b n ∧ n≤(source b (count b n)).x+(source b (count b n)).y := by
  constructor
  · induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => rw [count];omega
  rw [reach,stage]
  split <;> dsimp only <;> omega

def encode (s : Two.CM.State) :=
  if s.pc=2 then Transfer.word s.y s.x else Transfer.word s.x s.y

theorem encoded (rev : Bool) (a b : Nat) : encode (stage rev a b)=Transfer.word a b := by
  cases rev <;> rfl

variable {x : Trace} {b n k : Nat}

theorem atZero (h : Live x) (v : Valid x 0 (Transfer.word 0 b) (date b n)) :
    pending x 0 (Transfer.word 0 b) (date b n)=encode (source b (count b n)) := by
  rw [reach,encoded]
  exact (atDate h (initial _) v).2

theorem inside (h : Live x) (l : k≤b+n+1)
    (v : Valid x 0 (Transfer.word 0 b) (date b n+(2+Transfer.width (b+n+1) 0*k))) :
    pending x 0 (Transfer.word 0 b) (date b n+(2+Transfer.width (b+n+1) 0*k))=
      encode (source b (count b n+(cost (orient n)+2*k))) := by
  rw [split] at v
  obtain ⟨g,r⟩ := atDate h (initial _) v.1
  have f := v.2
  rw [r,split] at f
  obtain ⟨t,w,_⟩ := reverse h g f.1
  have p := f.2
  rw [w] at p
  rw [compose,r,compose,w,between b n k l,encoded]
  have e := (sweep h t l p).2.1
  rw [Nat.zero_add k] at e
  exact e

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce
