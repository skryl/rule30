import Rule30.TrackRibbonLink

/-! Input in four-letter groups and a final letter. All source
letters appear in their original order. A fixed high follows the
third letter of every group. Each other letter has a second literal
copy so that discarded data do not change the net phase. -/
namespace Rule30.TrackRibbon
open Watched.Control.Seven.Edge.Sound.RelayGate
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

abbrev Group := Bool × Bool × Bool × Bool
def letters (g : Group) : Word := [g.1,g.2.1,g.2.2.1,g.2.2.2]
def useful (g : Group) := g.2.2.1
def block (g : Group) : Word :=
  [g.1,g.1,g.2.1,g.2.1,useful g,true,g.2.2.2,g.2.2.2]
def input (gs : List Group) (b : Bool) := gs.flatMap letters ++ [b]
def feed (gs : List Group) (b : Bool) := gs.flatMap block ++ [b,b]
def write : Word → Word
  | a::b::d::c::v => block (a,b,d,c) ++ write v
  | v => v.flatMap (fun b => [b,b])

def install (w : Word) := Penta.Parity.board (write w)

theorem decompose (n : Nat) (w : Word) (l : w.length=4*n+1) :
    ∃gs b,gs.length=n ∧ w=input gs b := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => contradiction
    | cons a v =>
      have q : v.length=0 := by simp only [List.length_cons] at l;omega
      rw [List.length_eq_zero_iff.mp q]
      exact ⟨[],a,rfl,rfl⟩
  | succ n ih =>
    match w with
    | [] | [_] | [_,_] | [_,_,_] => simp at l <;> omega
    | a::b::d::c::w =>
      obtain ⟨gs,t,r,e⟩ := ih w (by simp only [List.length_cons] at l;omega)
      exact ⟨(a,b,d,c)::gs,t,by simp [r],by rw [e];rfl⟩

theorem layout (gs : List Group) (b : Bool) : write (input gs b)=feed gs b := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change write (g.1::g.2.1::useful g::g.2.2.2::input gs b)=_
    rw [write,ih]
    rfl

theorem size (gs : List Group) (b : Bool) : (input gs b).length=4*gs.length+1 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change (letters g ++ input gs b).length=_
    rw [List.length_append,ih,List.length_cons,show (letters g).length=4 from rfl];omega

theorem width (gs : List Group) (b : Bool) : (feed gs b).length=8*gs.length+2 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change (block g ++ feed gs b).length=_
    rw [List.length_append,ih,List.length_cons,show (block g).length=8 from rfl];omega

theorem block_phase (g : Group) : Fold.parity (block g)=(!useful g) := by
  rcases g with ⟨a,b,d,c⟩
  cases a <;> cases b <;> cases d <;> cases c <;> rfl

variable {x : Row} {n j : Nat} {v : Word} {p : Bool} {g : Group}

theorem Posted.group (h : Posted x n j (block g ++ v) p) :
    sample (focus x n (j+4))=shown (useful g) p ∧
    Posted x n (j+8) v (p ^^ !useful g) := by
  let pre := [g.1,g.1,g.2.1,g.2.1]
  let rest := useful g::true::g.2.2.2::g.2.2.2::v
  have r : Posted x n j (pre++rest) p := h
  have u := (Posted.skip (u:=pre) (v:=rest) r)
  have a : Fold.parity pre=false := by
    unfold pre
    cases g.1 <;> cases g.2.1 <;> rfl
  rw [a,Bool.xor_false] at u
  have z := h.skip
  rw [block_phase] at z
  exact ⟨u.read,z⟩

theorem ready (gs : List Group) (b : Bool) :
    Posted (install (input gs b)) (8*gs.length+2) 0 (feed gs b) false := by
  rw [install,layout,←width gs b]
  exact armed _

theorem literal (u v : List Group) (a b d c e : Bool) :
    let w := input (u++(a,b,d,c)::v) e
    let w' := input (u++(a,b,!d,c)::v) e
    let t := Fold.letter (8*u.length+4)
    let z := Fold.address (2*w.length) (8*u.length+4)
    run (install w) t z=d ∧ run (install w') t=Recurrent.toggle (run (install w) t) z := by
  let pre := u.flatMap block ++ [a,a,b,b]
  let tail := true::c::c::feed v e
  have l : pre.length=8*u.length+4 := by
    have r := width u e
    simp only [feed,List.length_append,List.length_cons,List.length_nil] at r
    simp only [pre,List.length_append,List.length_cons,List.length_nil];omega
  have y (r : Bool) : feed (u++(a,b,r,c)::v) e=pre++r::tail := by
    simp [feed,pre,block,useful,tail,List.flatMap_append]
  have k : (pre++d::tail).length=2*(input (u++(a,b,d,c)::v) e).length := by
    rw [←y,width,size];omega
  have r := Penta.Parity.literal pre tail d
  have f := Penta.Parity.launch pre tail d
  rw [Penta.Parity.dataAt,l,k] at r
  rw [l,k] at f
  dsimp only
  rw [install,install,layout,layout,y,y]
  exact ⟨r,f⟩

end Rule30.TrackRibbon
