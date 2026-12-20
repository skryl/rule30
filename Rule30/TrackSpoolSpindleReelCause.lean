import Rule30.TrackSpoolSpindleReelAfter

/-!
At any one bit of P, an accepted lane writes either a literal X(1)
or an empty byte. These differ at a single physical site. Editing just
this generated X cell changes the subsequent carrier, the remaining
high program and all reread instructions to the other input's path.
-/
namespace Rule30.TrackSpool.Spindle.Reel
open HiddenTile.Ivy.Fifo (Word)
open StripPlan (Part)
open Pass (Letter mode select)
open Burst (Symbol odd)
open Ruler (frame)
set_option maxHeartbeats 4000000

def tick (n r : Nat) := advance n (r+1)+17
def site (j : Int) (n r : Nat) := start j n (r+1)-27
def change (x : Row) (j : Int) (b : Bool) := HiddenTile.Cascade.set x (j+6) b
def remaining (n : Nat) := 7+date n
def rest (j : Int) (n : Nat) := line (j-12) n

def Waiting (x : Row) (j : Int) (b : Bool) (v : Word) (u : List Op) :=
  Burst.Z x j (some true) (some b) true ∧
  StripPlan.Ready x j (Burst.r (some true) true true::
    (Burst.body true true v++program true u))

theorem append (P v : Word) :
    Burst.body true true (P++v)=Burst.body true true P++Burst.body true true v := by
  induction P with
  | nil => rfl
  | cons a w ih =>
    rw [List.cons_append,Burst.body,Burst.body,ih,List.append_assoc]

variable {x : Row} {j : Int} {P v : Word} {n i : Nat}
  {b : Bool} {u : List Op}

theorem Lane.reach (h : Lane x j (P++true::v) i 0 n b u)
    (l : 2^n∣i) (o : odd i n=true) :
    Waiting (frame x (tick n P.length)) (site j n P.length) b v u := by
  have g := h.header
  rw [select,if_pos l,o,Burst.program,show (some b).isSome=true by rfl,append,
    Burst.body,List.append_assoc,List.append_assoc] at g
  obtain ⟨_,_,f,d⟩ := Burst.runPart (a:=some b) (c:=none) g.1 g.2
  obtain ⟨r,s⟩ := body (a:=some b) f d
  simp only [Burst.parts,List.cons_append,List.nil_append] at s
  obtain ⟨y,e⟩ := Burst.issue (a:=some b) (c:=some true) r s
  obtain ⟨z,a⟩ := y.consume e
  rw [tick,advance,site,start,show date (P.length+1)=24+date P.length by unfold date;omega,
    Ruler.add,Ruler.add,Ruler.add,next]
  rw [←Ruler.add,show line (axis j n-39) P.length-14-13=
      line (axis j n-39) P.length-27 by omega] at z a
  exact ⟨z,a⟩

theorem Waiting.resume (h : Waiting x j b v u) :
    Loaded (frame x (remaining v.length)) (rest j v.length) (some b) u := by
  obtain ⟨l,s⟩ := Burst.Z.recover h.1 h.2
  rw [remaining,Ruler.add]
  exact body (a:=some b) l s

theorem Waiting.raw (h : Waiting x j b v u) : x (j+6)=b := by
  have a := h.1 6 (by decide)
  exact a.trans (by cases b <;> rfl)

theorem Waiting.edit (h : Waiting x j b v u) (d : Bool) : Waiting (change x j d) j d v u := by
  constructor
  · intro r l
    rw [change,HiddenTile.Cascade.set]
    by_cases p : r=6
    · rw [p,if_pos (by omega)]
      cases d <;> rfl
    rw [if_neg (by omega),h.1 r l]
    exact (by decide : ∀a c : Bool,∀i : Fin 8,i.val≠6 →
      (Burst.second (some true) (some a) true).testBit i.val =
        (Burst.second (some true) (some c) true).testBit i.val) b d ⟨r,l⟩ p
  intro r l
  rw [change,HiddenTile.Cascade.set,if_neg (by omega)]
  exact h.2 r l

theorem Lane.cause (h : Lane x j (P++true::v) i 0 n b u)
    (l : 2^n∣i) (o : odd i n=true) (d : Bool) :
    let X := frame x (tick n P.length)
    let k := site j n P.length
    let Z := change X k d
    X (k+6)=b ∧ Z (k+6)=d ∧ (∀r,r≠k+6 → Z r=X r) ∧
    Loaded (frame X (remaining v.length)) (rest k v.length) (some b) u ∧
    Loaded (frame Z (remaining v.length)) (rest k v.length) (some d) u := by
  have a := h.reach l o
  have f := a.edit d
  exact ⟨a.raw,f.raw,fun r e => by rw [change,HiddenTile.Cascade.set,if_neg e],
    a.resume,f.resume⟩

end Rule30.TrackSpool.Spindle.Reel
