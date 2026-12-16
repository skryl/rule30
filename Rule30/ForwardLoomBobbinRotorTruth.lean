import Rule30.ForwardLoomBobbinRotorEnd

/-! All sixteen truth tables at fixed commands. A check reads
consecutive whole generated rows, with the theorem below converting
each indexed bit to an actual high or low command. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Rotor
open HiddenTile.Ivy.Fifo (Word line table tick)

def movie (p : Digit) (w : Word) : Nat → Word
  | 0 => []
  | n+1 =>
    let s := scan p w
    w++movie s.write (children s.ones) n

theorem movie.read {u w : Word} {t : Nat} (e : line source u t=w)
    (n k : Nat) (a : k<(movie (phase t) w n).length) :
    tip (line source u (t+k))=(movie (phase t) w n)[k]?.getD false := by
  induction n generalizing k t w with
  | zero => change k<0 at a;omega
  | succ n ih =>
    rw [movie] at a ⊢
    by_cases b : k<w.length
    · rw [List.getElem?_append_left b]
      exact (offset u w [] t k (e.trans (List.append_nil _).symm) b).2
    have h := produced u t
    rw [Fifo.read,e] at h
    rw [List.getElem?_append_right (by omega),scan.write,
        show t+k=t+w.length+(k-w.length) by omega]
    apply ih h
    rw [List.length_append,scan.write] at a
    omega

def dates : List Nat := [340,360,350,349,595,607,364,385,354,368,611,601,344,773,357,343]
def track (x y : Bool) := movie 0 (input x y) 13
def sample (x y : Bool) := dates.map fun t=>(track x y)[t]?.getD false

def row (x y : Bool) : Word :=
  if x then
    if y then [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true]
    else [false,false,true,true,false,false,true,true,false,false,true,true,false,false,true,true]
  else if y then [false,false,false,false,true,true,true,true,false,false,false,false,true,true,true,true]
  else [false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true]

theorem sampled (x y : Bool) :
    773<(track x y).length ∧ sample x y=row x y := by
  cases x <;> cases y <;> decide +kernel

def index (a b c d : Bool) := 8*a.toNat+4*b.toNat+2*c.toNat+d.toNat
def pick (a b c d : Bool) := dates[index a b c d]?.getD 0
def truth (a b c d x y : Bool) := if x then (if y then d else c) else (if y then b else a)

theorem listed (a b c d : Bool) :
    340≤pick a b c d ∧ pick a b c d≤773 ∧
    dates[index a b c d]?=some (pick a b c d) ∧
    ∀x y,(row x y)[index a b c d]?=some (truth a b c d x y) := by
  decide +revert

theorem result (a b c d x y : Bool) :
    tip (line source (input x y) (pick a b c d))=truth a b c d x y := by
  obtain ⟨_,l,p,h⟩ := listed a b c d
  obtain ⟨r,e⟩ := sampled x y
  have z := congrArg (fun w : Word=>w[index a b c d]?) e
  dsimp only [sample] at z
  rw [List.getElem?_map,p,h] at z
  have g := movie.read (u:=input x y) (w:=input x y) (t:=0) rfl 13 (pick a b c d)
    (Nat.lt_of_le_of_lt l r)
  rw [Nat.zero_add] at g
  exact g.trans (Option.some.inj z)

theorem complete (f : Bool → Bool → Bool) :
    ∃t,340≤t ∧ t≤773 ∧ ∀x y,∃u,
      line source (input x y) t=f x y::u ∧
      line source (input x y) (t+1)=if f x y then u++table source t else u := by
  let t := pick (f false false) (f false true) (f true false) (f true true)
  obtain ⟨l,r,_⟩ := listed (f false false) (f false true) (f true false) (f true true)
  refine ⟨t,l,r,?_⟩
  intro x y
  have g : tip (line source (input x y) t)=f x y := by
    unfold t
    rw [result]
    cases x <;> cases y <;> rfl
  cases h : line source (input x y) t with
  | nil =>
    have e := (exhaust x y t).mp h
    unfold t at e
    omega
  | cons b u =>
    rw [h] at g
    change b=f x y at g
    subst b
    exact ⟨u,rfl,by rw [tick,h];rfl⟩

theorem nand (x y : Bool) : tip (line source (input x y) 357)=(!(x && y)) := by
  have e := result true true true false x y
  cases x <;> cases y <;> exact e

theorem conjunction (x y : Bool) : tip (line source (input x y) 360)=(x && y) := by
  have e := result false false false true x y
  cases x <;> cases y <;> exact e

theorem xor (x y : Bool) : tip (line source (input x y) 364)=(x ^^ y) := by
  have e := result false true true false x y
  cases x <;> cases y <;> exact e

end Rule30.ForwardLoom.Bobbin.Fifo.Rotor
