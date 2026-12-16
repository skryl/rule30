import Rule30.DoubleRelayBobbinDiagonalJoin

/-! The diagonal program is ordinary finite code. Start at its first
label with the power of two representing its own table. Preparation
produces precisely the input number that asks about this very run. -/
namespace Rule30.DoubleRelay.Bobbin.Diagonal
open Two
set_option Elab.async false

inductive Site (m : Nat) where
  | start | enter | quit | loop
  | init (i : Fin width)
  | ask (j : Fin m)
  deriving DecidableEq, Repr

variable {m : Nat}

def layout (m : Nat) : List (Site m) :=
  [.start,.enter,.quit,.loop] ++ List.ofFn Site.init ++ List.ofFn Site.ask

theorem all (q : Site m) : q ∈ layout m := by
  cases q with
  | init i => exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_ofFn.mpr ⟨i,rfl⟩))
  | ask j => exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  | _ =>
    apply List.mem_append_left
    apply List.mem_append_left
    simp

abbrev Exit (m : Nat) := Fin m → Instr (Site m)

variable (d : Fin m → Instr (Fin m)) (e : Fin m) (f : Exit m)

def body : Site m → Instr (Site m)
  | .start => .incY .enter
  | .enter => .decY (.init (seed 0).pc) .quit
  | .quit => .halt
  | .loop => .incX .loop
  | .init i => replace .init (.decY (.ask e) (.ask e)) (pre i)
  | .ask j => replace .ask (f j) (d j)

def assembled := Assemble.table (body d e f) (layout m)

def argument (p : Nat) : Config (Site m) := ⟨.start,2^p,0⟩

def query (n : Nat) : Config (Site m) := ⟨.ask e,n,0⟩

theorem calls (p : Nat) :
    Run (body d e f) (argument p) ↔
      Run (body d e f) (query e (Universal.pack p (2^p) 0 0 0 0)) := by
  have beginAt : Two.step (body d e f) (Two.step (body d e f) (argument p)) =
      embed Site.init (seed p) := rfl
  rw [forward,forward,beginAt]
  obtain ⟨k,h,u,v⟩ := prepared p
  have r (i : Fin width) :
      body d e f (.init i)=replace .init (.decY (.ask e) (.ask e)) (pre i) := rfl
  rw [embeddedUntil (endAt:=fun _ => .decY (.ask e) (.ask e)) r (seed p) k h,forward]
  generalize iterateSource (Two.step pre) (seed p) k = s at *
  obtain ⟨q,x,y⟩ := s
  change x=_ at u
  change y=_ at v
  subst x y
  change pre q=.halt at h
  simp [Two.step,embed,body,h,replace,query]

def row := Universal.data (assembled d e f)

def request := Universal.pack (row d e f) (2^(row d e f)) 0 0 0 0

def trial := Assemble.state (layout m) (argument (row d e f) (m:=m))

theorem first : (trial d e f).pc.val=0 := by
  change (Assemble.address (Site.start : Site m) (layout m)).val=0
  rfl

theorem self : Universal.number (assembled d e f) (trial d e f)=request d e f := by
  rw [Universal.number,first]
  rfl

def target (n : Nat) : Prop :=
  Run Universal.program ⟨Universal.entry,n,0⟩

theorem diagonal :
    target (request d e f) ↔ Run (body d e f) (query e (request d e f)) := by
  have g : Assemble.Closed (body d e f) (layout m) := fun _ _ => all _
  have h := Universal.fixed (assembled d e f) (trial d e f)
  rw [self] at h
  exact h.trans ((g.equivalent (c:=argument (row d e f)) (all _)).symm.trans
    (calls d e f (row d e f)))

end Rule30.DoubleRelay.Bobbin.Diagonal
