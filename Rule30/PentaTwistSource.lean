import Rule30.PentaTwistCases

/-! Each of two input digits independently appends a zero or nothing.
The relative displacement of the next three highs determines digit
five. Both inputs occur exactly once in the logical control. -/
namespace Rule30.Penta.Slant.Twist
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def control (x y : Bool) : Word :=
  [false,x,false,!y,true,true,true,false,true,false,false,false]

def zeros (x : Bool) : Word := if x then [false] else []
def output (x y : Bool) : Word :=
  zeros x ++ zeros (!y) ++ [true,false,false,true,false,true,false]

def set (x y d : Bool) : Word :=
  (output x y).take 5 ++ d::(output x y).drop 6

def startWord (x y : Bool) (l r : Word) := control x y ++ input l r
def nextWord (x y d : Bool) (l r : Word) := set x y d ++ (words false l ++ words true r)

theorem size (x y : Bool) (l r : Word) :
    (startWord x y l r).length=12+4*(l.length+r.length) := by
  rw [startWord,List.length_append,Slant.size];rfl

theorem computed (x y : Bool) :
    produced (highs 0 (control x y))=output x y ∧
      set x y (x ^^ y)=output x y ∧ (output x y)[5]?=some (x ^^ y) := by
  cases x <;> cases y <;> exact ⟨rfl,rfl,rfl⟩

theorem issued (x y : Bool) (l r : Word) :
    tape (startWord x y l r) 12=input l r++output x y := by
  have e := block (startWord x y l r) 0 (control x y) (input l r) rfl
  rw [(computed x y).1] at e
  exact e

theorem complete (x y : Bool) (l r : Word) :
    let w := startWord x y l r
    tape w w.length=nextWord x y (x ^^ y) l r := by
  have e := block (startWord x y l r) 0 (startWord x y l r) [] (List.append_nil _).symm
  rw [Nat.zero_add,List.nil_append] at e
  dsimp only
  rw [e,nextWord,(computed x y).2.1,←(computed x y).1,startWord,concat,
    show (control x y).length=12 by rfl,input,concat,width,
    start _ _ _ rfl,start _ _ _ (by omega),produced,List.flatMap_append,List.flatMap_append]
  rfl

def controls (p d : Bool) : Word :=
  if p then (if d then [false,true,true] else [false,true])
  else (if d then [true,false,true,false] else [true,false,false])

theorem prefixList (x y d : Bool) :
    phase (set x y d).length=(x ^^ y) ∧ highs 0 (set x y d)=controls (x ^^ y) d := by
  cases x <;> cases y <;> cases d <;> exact ⟨rfl,rfl⟩

theorem tailList (l r : Word) (t : Nat) :
    highs t (words false l++words true r)=runs (phase t) (l.count true) (r.count true) := by
  have e : words false l++words true r=produced (runs false (2*l.count true) (2*r.count true)) := by
    rw [runs,show opposite false (2*l.count true)=true by simp [opposite,phase],
      produced,List.flatMap_append]
    rfl
  rw [e]
  cases p : phase t
  case false => exact (evenMove false (l.count true) (r.count true) t p).2
  exact (oddMove false (l.count true) (r.count true) t p).2

theorem present (x y d : Bool) (l r : Word) (n m : Nat)
    (a : l.count true=2*(2*n)) (b : r.count true=2*(2*m)) :
    Present (nextWord x y d l r) 0 (x ^^ y)
      (controls (x ^^ y) d ++ runs (x ^^ y) (2*(2*n)) (2*(2*m))) := by
  let w := nextWord x y d l r
  change phase (0+w.length)=_ ∧ highs 0 w=_
  dsimp only [w,nextWord]
  obtain ⟨g,h⟩ := prefixList x y d
  rw [Nat.zero_add,List.length_append,List.length_append,amount,amount,concat,h,Nat.zero_add,
    tailList,g,a,b]
  exact ⟨by rw [←g,phase,phase,show ((set x y d).length+(3*(2*(2*n))+3*(2*(2*m))))%2=(set x y d).length%2 by omega],rfl⟩

theorem verdict (x y d : Bool) (l r : Word) (a b : Nat)
    (p : l.count true=12*a+4) (q : r.count true=12*b) (bound : a<2*b) :
    drains (nextWord x y d l r) ↔ d=true ∧ a<b := by
  have h := present x y d l r (3*a+1) (3*b) (by omega) (by omega)
  cases e : x ^^ y <;> rw [e] at h <;> cases d
  · rw [blocked h];simp [Lever.third];omega
  · rw [inserted h];simp [band];omega
  · rw [deleted h];simp [Lever.third];omega
  rw [enabled h];simp [band];omega

def dozen (w : Word) := Lever.triple ((w++w)++(w++w))
def lhs (u : Word) := [true,true,true,true]++dozen (pad u.length u)
def rhs (u v : Word) := dozen (pad u.length v)
def program (x y : Bool) (u v : Word) := startWord x y (lhs u) (rhs u v)
def generated (x y d : Bool) (u v : Word) := nextWord x y d (lhs u) (rhs u v)

theorem counts (u v : Word) :
    (lhs u).count true=12*(u.count true+u.length+1)+4 ∧
      (rhs u v).count true=12*(v.count true+u.length+1) := by
  simp [lhs,rhs,dozen,Lever.triple,List.count_append,score];omega

theorem test (x y d : Bool) (u v : Word) :
    drains (generated x y d u v) ↔ d=true ∧ u.count true<v.count true := by
  have p := counts u v
  have h := short u
  rw [generated,verdict _ _ _ _ _ _ _ p.1 p.2 (by omega)]
  exact and_congr_right (fun _ => by omega)

end Rule30.Penta.Slant.Twist
