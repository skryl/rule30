import Rule30.WatchHeadBeaconDecode

/-!
One series of physical write decisions determines an arbitrarily
long prefix. No preparation or reader specific to a pair of inputs
is needed. Every earlier payload bit therefore affects the choice
of a later gate.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass.Pulse (Word)
open Ruler (frame)
open Counter (tap)

def toggle (z : Word) (x : Row) (t i : Nat) :=
  let r := target z t i
  frame (mount z x) t r ^^ frame (mount z x) (t+1) r

theorem action (z : Word) (x : Row) (t i : Nat) (h : i<z.length) :
    toggle z x t i=value z x t i := by
  dsimp only [toggle]
  rw [write z x t i h]
  simp

def line (z : Word) (x : Row) (t : Nat) (j : Int) :=
  frame (mount z x) t (tip z t+j)

theorem next (z : Word) (x : Row) (t : Nat) (j : Int) :
    line z x (t+1) j=
      localRule (line z x t (j-2)) (line z x t (j-1)) (line z x t j) := by
  unfold line
  rw [HeadPilot.tick,advance,show tip z t-2+j=tip z t+(j-2) by omega,
    show tip z t+(j-2)+1=tip z t+(j-1) by omega,show tip z t+(j-2)+2=tip z t+j by omega]

def series (z : Word) (x : Row) (s i : Nat) :=
  List.ofFn fun k : Fin (2^i) => toggle z x (s+k.val) i

/-- Continue by the guaranteed complement relation. -/
def continueTrace (h : Word) (i : Nat) (k : Nat) : Bool :=
  if k<2^i then h[k]?.getD false else !continueTrace h i (k-2^i)
termination_by k
decreasing_by have := Nat.two_pow_pos i;omega

/-- Two adjacent columns determine the earlier column. The first
one is the current trace and the second is the permanent zero. -/
def backwards (g : Nat → Bool) : Nat → Nat → Bool
  | 0,t => g t
  | 1,_ => false
  | n+2,t => backwards g n (t+1) ^^ (backwards g (n+1) t || backwards g n t)

def recover (i : Nat) (h : Word) :=
  List.ofFn fun j : Fin (i+1) =>
    backwards (continueTrace h i) (tap i-tap j.val) 0

theorem continued (z : Word) (x : Row) (s i : Nat) (a : i<z.length) (k : Nat) :
    continueTrace (series z x s i) i k=value z x (s+k) i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [continueTrace]
    split
    · rename_i e
      simp [series,e,action _ _ _ _ a]
    have d := Nat.two_pow_pos i
    rw [ih _ (by omega),show s+k=s+(k-2^i)+2^i by omega,flip _ _ _ _ a]

theorem retreat (z : Word) (x : Row) (s i : Nat) (a : i<z.length) (n k : Nat) :
    backwards (continueTrace (series z x s i) i) n k=
      line z x (s+k) (↑(tap i)-↑n) := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    match n with
    | 0 =>
      rw [backwards,continued _ _ _ _ a,Int.natCast_zero,Int.sub_zero]
      rfl
    | 1 =>
      rw [backwards,line,Int.natCast_one,←Int.add_sub_assoc,←cell,low _ _ _ _ a]
    | n+2 =>
      rw [backwards,ih n (by omega),ih (n+1) (by omega),ih n (by omega),
        ←Nat.add_assoc,next,show (tap i:Int)-↑n-2=↑(tap i)-↑(n+2:Nat) by omega,
        show (tap i:Int)-↑n-1=↑(tap i)-↑(n+1:Nat) by omega,localRule]
      simp

/-- A single moving ray of command data for 2^i ticks recovers
the whole contemporaneous prefix through bit i. -/
theorem reader (z : Word) (x : Row) (s i : Nat) (a : i<z.length) :
    recover i (series z x (s+1) i)=(Fanout.observe z s).take (i+1) := by
  apply List.ext_getElem
  · simp [recover];omega
  intro j h _
  have l : j≤i := by simp [recover] at h;omega
  have d : tap j≤tap i := by
    rcases Nat.eq_or_lt_of_le l with rfl|r
    · exact Nat.le_refl _
    exact Nat.le_of_lt (Counter.increasing r)
  rw [List.getElem_take,←input z x s j (by omega)]
  simp only [recover,List.getElem_ofFn,retreat z x _ _ a,Nat.add_zero,
    show (tap i:Int)-↑(tap i-tap j:Nat)=↑(tap j) by omega]
  rfl

theorem serial {z v : Word} {x y : Row} {s i : Nat} (a : i<z.length) (b : i<v.length)
    (h : ∀ k<2^i,toggle z x (s+1+k) i=toggle v y (s+1+k) i) :
    z.take (i+1)=v.take (i+1) := by
  have e : series z x (s+1) i=series v y (s+1) i := by
    unfold series
    apply congrArg List.ofFn
    funext k
    exact h k.val k.isLt
  have f := congrArg (recover i) e
  rw [reader _ _ _ _ a,reader _ _ _ _ b,narrow,narrow] at f
  exact inverse s f

theorem sensitive {z v : Word} (x y : Row) (s i : Nat)
    (a : i<z.length) (b : i<v.length) (d : z.take (i+1)≠v.take (i+1)) :
    ∃ k<2^i,toggle z x (s+1+k) i≠toggle v y (s+1+k) i := by
  by_cases e : ∃ k<2^i,toggle z x (s+1+k) i≠toggle v y (s+1+k) i
  · exact e
  exact False.elim (d (serial (x:=x) (y:=y) (s:=s) a b
    (fun k l => Classical.byContradiction fun h => e ⟨k,l,h⟩)))

end Rule30.HeadBeacon
