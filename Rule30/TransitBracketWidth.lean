import Rule30.TransitBracketDigits

/-!
For each fixed Bell table the minimum width is at least 45,760
ticks with any positive payload. A compact installation with an
external table has a smaller possible gap at the empty input.
-/
namespace Rule30.Transit.Bracket.Chime
open Rotor.Front.Pair.Compass
open Pulse (Word)
open _root_.Rule30.Plan (Target)
open Bell (armed body terminal)
open Queue.Filter (Mark)

variable {p : Target} {z m L : Nat} {x y w : Word} {a b c : Bool}

theorem group (l : body p z 0 (a::x)<body p z 0 (b::y))
    (r : body p z 0 (b::y)<body p z 0 (c::w)) (s : ¬Mark p (c::w)) :
    body p z 0 (a::x)+1430≤body p z 0 (c::w) := by
  apply Classical.byContradiction
  intro bad
  have g := split l (by omega)
  have h := split r (by omega)
  rcases suffix x y g.1 g.2 with ⟨rfl,rfl⟩|⟨i,j,v,rfl,rfl⟩
  · rcases suffix [] w h.1 h.2 with ⟨_,rfl⟩|⟨i,j,v,f,_⟩
    · cases a <;> cases b <;> cases c <;> omega
    contradiction
  rcases suffix (j::v) w h.1 h.2 with ⟨f,_⟩|⟨k,n,u,f,rfl⟩
  · contradiction
  obtain ⟨rfl,rfl⟩ := List.cons.inj f
  rw [score,score] at l r
  rw [score,score] at bad
  have := scoreBound (armed p 0) (armed p 1) a i b j c n (silent s) (by omega) (by omega)
  omega

def first (p : Target) (z : Nat) := 63*terminal z + if armed p 0 then 54 else 60

def gap (p : Target) (z : Nat) := min 1430 (first p z)

theorem singleton (p : Target) (z : Nat) :
    body p z 0 [false]=terminal z+first p z := by
  have f : Bell.digit p 0 false none=if armed p 0 then 54 else 60 := by
    rw [Bell.digit,Bell.cost]
    cases armed p 0 <;> cases armed p (0+1) <;> decide
  rw [body,body,List.head?_nil,f,first]
  omega

theorem longer (h : body p z 0 x<body p z 0 y) : ∃ b v, y=b::v := by
  cases y with
  | nil => rw [body] at h;have := Bell.shape p z 0 x; omega
  | cons b v => exact ⟨b,v,rfl⟩

theorem earliest (l : body p z 0 []<body p z 0 y) (r : body p z 0 y<body p z 0 w) :
    terminal z+first p z≤body p z 0 w := by
  obtain ⟨a,v,rfl⟩ := longer l
  obtain ⟨b,u,rfl⟩ := longer r
  rw [←singleton]
  have more (b c : Bool) (u : Word) :
      body p z 0 [true]<body p z 0 (b::c::u) ∧ body p z 0 [false]<body p z 0 (b::c::u) := by
    have h := high p z 1 c u
    have e : 12≤terminal z := by rw [terminal];omega
    rw [body.eq_2 p z 0 true [],body.eq_2 p z 0 false [],body.eq_2 p z 0 b _,Bell.digit,Bell.digit,Bell.digit,show 0+1=1 from rfl]
    rw [show body p z 1 []=terminal z from rfl]
    omega
  cases u with
  | cons c u => exact Nat.le_of_lt (more b c u).2
  | nil =>
    cases b with
    | false => exact Nat.le_refl _
    | true =>
      cases v with
      | nil =>
        have g : body p z 0 [true]<body p z 0 [false] := by
          rw [body.eq_2 p z 0 true [],body.eq_2 p z 0 false [],List.head?_nil,Bell.digit,Bell.digit,Bell.cost,Bell.cost]
          cases armed p 0 <;> cases armed p (0+1) <;>
            simp [Bell.delta,Bell.preview,Bell.charge,Bell.base,Bell.odd]
        cases a <;> omega
      | cons b v => have := (more a b v).1; omega

theorem distance (l : body p z 0 x<body p z 0 y)
    (r : body p z 0 y<body p z 0 w) (s : ¬Mark p w) :
    body p z 0 x+gap p z≤body p z 0 w := by
  cases x with
  | nil => have := earliest l r;rw [body,gap];omega
  | cons a x =>
    obtain ⟨b,y,rfl⟩ := longer l
    obtain ⟨c,w,rfl⟩ := longer r
    have := group l r s
    unfold gap;omega

theorem bound (h : (setup p z).bracket m L) : gap p z*32≤L := by
  obtain ⟨x,y,w,a,b,c,l,r,k,_⟩ := h
  have uniq {u v : Word} (e : body p z 0 u=body p z 0 v) : u=v := by
    have := congrArg (Bell.read 0) e
    rwa [Bell.recovered,Bell.recovered] at this
  have h₁ : body p z 0 x≠body p z 0 y := fun e => a ((uniq e).symm ▸ b)
  have h₂ : body p z 0 y≠body p z 0 w := fun e => c ((uniq e) ▸ b)
  simp only [setup] at l r k
  have := distance (p:=p) (z:=z) (x:=x) (y:=y) (w:=w) (by omega) (by omega) c
  omega

theorem positive (p : Target) {z : Nat} (h : 0<z) : gap p z=1430 := by
  rw [gap,first,terminal]
  omega

end Rule30.Transit.Bracket.Chime
