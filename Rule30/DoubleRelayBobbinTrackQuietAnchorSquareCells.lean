import Rule30.DoubleRelayBobbinTrackQuietAnchorSquareChoose

/-! Only the two selected marker fields write. Both orientations
of either marker preserve width and the offsets of all data digits. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
open HiddenTile.Ivy.Fifo (Word line)
open TrackBeacon (clock)
open Axis
open Four (relay source table)
set_option Elab.async false


structure Cell where
  bit : Bool
  mark : Option Bool

def block (c : Cell) : Word :=
  [false,!c.bit,decide (c.mark=some false),c.mark.isSome,decide (c.mark=some true),c.bit,false]
def strip (u : List Cell) := u.flatMap block
def plain (w : Word) : List Cell := w.map (fun b => ⟨b,none⟩)
def neutral (w : Word) := strip (plain w)

def place (c : Cell) : Nat → List Cell → List Cell
  | 0,u => c::u
  | _+1,[] => [c]
  | j+1,e::u => e::place c j u

def cells (g : Gate) (w : Word) (x y : Bool) :=
  place ⟨x,some g.a⟩ (g.j+1) (place ⟨y,some g.b⟩ g.k (plain w))
def data (g : Gate) (w : Word) (x y : Bool) := strip (cells g w x y)
def packet (g : Gate) (w : Word) (x y : Bool) := Weave.input (data g w x y)

theorem oneMore (c : Cell) (j : Nat) (u : List Cell) :
    (place c j u).length=u.length+1 := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih => cases u <;> simp [place,ih]

theorem size (g : Gate) (w : Word) (x y : Bool) :
    (data g w x y).length=7*(w.length+2) := by
  have e (u : List Cell) : (strip u).length=7*u.length := by
    induction u with
    | nil => rfl
    | cons c u ih =>
      rw [strip,List.flatMap_cons,←strip,List.length_append,List.length_cons,ih]
      change 7+_=_
      omega
  rw [data,e,cells,oneMore,oneMore,plain,List.length_map]

theorem fields (c : Cell) (j : Nat) (u : List Cell) :
    (place c j u).map Cell.bit=put c.bit j (u.map Cell.bit) := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih => cases u <;> simp [place,put,ih]

theorem literal (g : Gate) (w : Word) (x y : Bool) :
    (cells g w x y).map Cell.bit=vector g.j g.k w x y := by
  rw [cells,fields,fields]
  simp [plain,List.map_map,Function.comp_def,vector]

def copies : Nat → Word
  | 0 => []
  | q+1 => [true,false,true,true,false,true] ++ copies q

theorem merge (a b : Nat) : copies a ++ copies b=copies (a+b) := by
  induction a with
  | zero => rw [copies,List.nil_append,Nat.zero_add]
  | succ a ih => rw [Nat.succ_add,copies,copies,List.append_assoc,ih]

def fired (c : Cell) := match c.mark with
  | none => 0
  | some v => (c.bit ^^ v).toNat

def amount : List Cell → Nat
  | [] => 0
  | c::u => fired c+amount u

def weight (g : Gate) (x y : Bool) := (x ^^ g.a).toNat+(y ^^ g.b).toNat

theorem contribution (c : Cell) (j : Nat) (u : List Cell) :
    amount (place c j u)=fired c+amount u := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    cases u with
    | nil => rfl
    | cons e u => rw [place,amount,amount,ih];omega

theorem count (g : Gate) (w : Word) (x y : Bool) :
    amount (cells g w x y)=weight g x y := by
  have e : amount (plain w)=0 := by
    induction w with
    | nil => rfl
    | cons b w ih => change 0+amount (plain w)=0;rw [Nat.zero_add,ih]
  rw [cells,contribution,contribution,e,Nat.add_zero]
  rfl

theorem cell (c : Cell) :
    relay.walk false false (block c)=(false,copies (fired c)) := by
  rcases c with ⟨x,_|v⟩
  · cases x <;> rfl
  cases x <;> cases v <;> rfl

theorem produce (g : Gate) (w : Word) (x y : Bool) :
    relay.walk false false (data g w x y)=(false,copies (weight g x y)) := by
  rw [data,←count]
  generalize cells g w x y=u
  induction u with
  | nil => rfl
  | cons c u ih =>
    rw [strip,List.flatMap_cons,←strip,Weave.Machine.append,cell]
    dsimp only
    rw [ih,amount,merge]

theorem regrow (q : Nat) : relay.walk false false (copies q)=(false,copies q) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [copies,Weave.Machine.append,
      show relay.walk false false [true,false,true,true,false,true]=
        (false,[true,false,true,true,false,true]) from rfl]
    dsimp only
    rw [ih]

theorem steady (g : Gate) (w : Word) (x y : Bool) (k : Nat) :
    Weave.state table (false,data g w x y) (k+1)=(false,copies (weight g x y)) := by
  rw [Four.table,Weave.Machine.simulated]
  induction k with
  | zero => exact produce _ _ _ _
  | succ k ih => rw [Weave.Machine.state,ih];exact regrow _

theorem gateValue (g : Gate) (x y : Bool) :
    copies (weight g x y)=[] ↔ corner g.a g.b x y=false := by
  rcases g with ⟨j,k,a,b⟩
  dsimp only [weight]
  decide +revert

theorem terminal (g : Gate) (w : Word) (x y : Bool) :
    Halts CTS.next CTS.halted (CTS.initial source (packet g w x y)) ↔
      corner g.a g.b x y=false := by
  change Weave.Stops table (false,data g w x y) ↔ _
  rw [Weave.terminal,←gateValue]
  constructor
  · rintro ⟨_|k,h⟩
    · change data g w x y=[] at h
      have t := size g w x y
      rw [h,List.length_nil] at t
      omega
    rw [steady] at h
    exact h
  exact fun e => ⟨1,by rw [steady];exact e⟩

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Square
