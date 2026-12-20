import Rule30.TrackSpoolSpindleReelRankTrace

/-!
A fixed template for a local doubling command with a quiet next
broadcast. It uses only the number of input symbols and fixed
controller constants. In particular the grid does not receive the
positions of any marks, the output letters, or the updated tape.
-/
namespace Rule30.TrackSpool.Spindle.Reel.Rank
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option maxHeartbeats 4500000
set_option maxRecDepth 3600

variable {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)

def quiet (y : α) := c.kind y=.broadcast ∧ c.flag y=false
def Good (x : α) := c.kind x=.localStep ∧ ∃y z,c.output false x=[y,z] ∧ quiet c y ∧ quiet c z
def zerosPerCell := a.room c .even+2-(16*a.B+1)-(2*(16*a.B+1))
def cellWidths := 16*a.B::(List.replicate (zerosPerCell a c) 0++[16*a.B,16*a.B])
def terminalWidths := 16*a.B::(List.replicate (a.extra c .even .last) 0++[18*a.B])
def grid : Nat → List Nat
  | 0 => terminalWidths a c
  | n+1 => cellWidths a c++grid n
def frame (lead : Bool) (w : List α) := Track.mark lead w++[Track.Sym.last]

variable {x y z : α} {w : List α} {v : List (Track.Sym α)}

theorem margins (b : Bool) (l : c.kind x=.localStep) :
    let s := Track.Sym.cell b x
    a.front .even s=0 ∧ a.back c .even s=2 := by
  let s := Track.Sym.cell b x
  have u := a.inside s
  have d := a.base
  have e : Track.Lane.even.addr a.B (a.place s)=4*a.B-a.place s := by
    rw [Track.Lane.addr,Track.Lane.stride,Track.Lane.offset,
      Nat.mod_eq_of_lt (show a.place s<8*a.B by omega),
      show 4*a.B+8*a.B-a.place s=(4*a.B-a.place s)+8*a.B by omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  have p : Track.width c a.B s=16*a.B := by
    simp [s,Track.width,l]
  change a.front .even s=0 ∧ a.back c .even s=2
  rw [Track.Alphabet.front,Track.Alphabet.back,e,p,Track.Lane.stride,Track.Lane.offset]
  refine ⟨Nat.div_eq_of_lt (by omega),Nat.div_eq_of_lt_le ?_ ?_⟩ <;> omega

theorem activeWidth (b : Bool) (h : quiet c y) : Track.width c a.B (.cell b y)=16*a.B := by
  rw [Track.width,h.1,h.2];rfl

theorem pair (b : Bool) (l : c.kind x=.localStep) (f : c.output false x=[y,z]) :
    Track.parts c .even (.cell b x)=(.shadow y,[.cell b y,.cell false z]) := by
  rw [Track.parts,Track.signal,l]
  simp only [f]
  rfl

theorem extra (b : Bool) (h : Good c x) : a.extra c .even (.cell b x)=zerosPerCell a c := by
  obtain ⟨l,y,z,f,r,s⟩ := h
  obtain ⟨d,e⟩ := margins a c b l
  rw [Track.Alphabet.extra,d,e,Track.Alphabet.left,Track.Alphabet.right,pair c b l f]
  dsimp only
  rw [a.block_length,a.tape_cons,a.tape_cons,List.length_append,List.length_append,
    a.block_length,a.block_length,activeWidth a c _ r,activeWidth a c _ s,
    show (a.tape c [true] []).length=0 from rfl,Track.width,List.length_singleton,
    zerosPerCell]
  omega
  intro e;cases e

theorem cellGrid (b : Bool) (h : Good c x) :
    template a c (Track.expand c (a.extra c) .even (.cell b x))=cellWidths a c := by
  have g := extra a c b h
  obtain ⟨l,y,z,f,r,s⟩ := h
  rw [Track.expand,g,pair c b l f]
  simp only [template,List.map_cons,List.map_append,List.map_replicate,List.map_nil,
    activeWidth a c _ r,activeWidth a c _ s]
  rfl
  intro e;cases e

theorem terminal :
    template a c (Track.expand c (a.extra c) .even .last)=terminalWidths a c := by
  simp only [Track.expand,Track.parts,template,List.map_cons,List.map_append,List.map_replicate,
    List.map_nil]
  rfl

theorem expandGrid (b : Bool) (g : ∀x∈w,Good c x)
    (h : Track.Trace c (a.extra c) .even (frame b w) v) :
    template a c v=grid a c w.length := by
  induction w generalizing b v with
  | nil =>
    change Track.Trace _ _ _ [.last] _ at h
    cases h with
    | last => exact terminal ..
    | cons _ r => cases r
  | cons x w ih =>
    have f := g x (by simp)
    have q : frame b (x::w)=.cell b x::frame false w := by cases w <;> rfl
    rw [q] at h
    cases h with
    | cons _ r =>
      rw [Track.next,f.1] at r
      have p := ih false (fun y e => g y (List.mem_cons_of_mem _ e)) r
      rw [List.length_cons,grid,template,List.map_append,←template,←template,cellGrid a c b f,p]

end Rule30.TrackSpool.Spindle.Reel.Rank
