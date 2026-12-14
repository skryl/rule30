import Rule30.TransitRouterIndicator

/-!
Encode a finite program with its own end marker. Read one leading
bit per record, followed by its value. The first zero leading bit
terminates parsing. Any number of further stages can follow it.
-/
namespace Rule30.Transit.Router
open Ruler Panel
open HeadContact (Train)

def records : List Bool → List Bool
  | [] => [false]
  | b::bs => true :: b :: records bs

def parse : Base → Row → Nat → Option (List Bool)
  | _,_,0 => none
  | s,x,n+1 =>
    if s.test x then
      let g := s.child true
      let b := g.test x
      (parse (g.child b) x n).map (b :: ·)
    else some []

theorem parsed {s : Base} (a : Blank s.e.seed) (bs tail : List Bool) (t n : Nat) :
    let x := frame (s.descend (records bs++tail)).e.seed t
    parse s x n=if bs.length<n then some bs else none := by
  induction n generalizing bs s with
  | zero => simp [parse]
  | succ n ih =>
    cases bs with
    | nil =>
      have v := (s.stage_live [] false tail t).tested a
      simp only [records,List.singleton_append,parse]
      change s.test (frame (s.descend (false::tail)).e.seed t)=false at v
      simp [v]
    | cons b bs =>
      have v := (s.stage_live [] true (b::(records bs++tail)) t).tested a
      have z := ((s.child true).stage_live [] b (records bs++tail) t).tested (Base.tail a _)
      change s.test (frame (s.descend (true::b::(records bs++tail))).e.seed t)=true at v
      change (s.child true).test
        (frame ((s.child true).descend (b::(records bs++tail))).e.seed t)=b at z
      simp only [records,List.cons_append,parse,v,if_true]
      rw [Base.descend,z,Base.descend,ih (Base.tail (Base.tail a _) _)]
      simp [List.length_cons]

def core (bs : List Bool) := root.descend (records bs)
def code (bs : List Bool) (b : Bool) := records bs++[b]
def seed (bs : List Bool) (b d : Bool) (h : Nat) := (core bs).encode b d h
def Reads (x : Row) (bs : List Bool) := ∃ n, parse root x n=some bs

variable (bs : List Bool) (b d : Bool) (h : Nat)

theorem shape :
    seed bs b d h=frame (root.descend (code bs b)).e.seed ((core bs).tick (rank b d h)) := by
  rw [code,Base.append,Base.descend,Base.descend]
  rfl

theorem present (t n : Nat) :
    parse root (frame (seed bs b d h) t) n=if bs.length<n then some bs else none := by
  rw [shape,← add]
  exact parsed root_blank bs [b] _ _

theorem reads (t : Nat) (cs : List Bool) :
    Reads (frame (seed bs b d h) t) cs ↔ bs=cs := by
  constructor
  · rintro ⟨n,v⟩
    rw [present] at v
    split at v
    · exact Option.some.inj v
    contradiction
  rintro rfl
  exact ⟨bs.length+1,by rw [present,if_pos (by omega)]⟩

theorem bounded (j : Int) (out : j<(core bs).q-2*↑((core bs).tick (rank b d h)) ∨ 0<j) :
    seed bs b d h j=false := by
  exact Base.finite (Base.tail (Base.clear root_blank (records bs)) b) _ _ out

theorem unique (cs : List Bool) (a z : Bool) (k : Nat)
    (eq : seed bs b d h=seed cs a z k) : bs=cs ∧ b=a ∧ d=z ∧ h=k := by
  have q := reads bs b d h 0 cs
  rw [eq,reads] at q
  have bc := q.mp rfl
  subst cs
  exact ⟨rfl,(core bs).unique b d h a z k eq⟩

end Rule30.Transit.Router
