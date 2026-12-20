import Rule30.TrackSpoolSpindleRevisitCause

/-!
A three-bit return path whose low bit is a literal X letter. A single
additional control cell chooses whether the register holds or increments
on every visit. The same phase-17 tile is sufficient for every value.
-/
namespace Rule30.TrackSpool.Spindle.Revisit.Byte
open Ruler (frame)
open HiddenTile (Strip tick)
set_option maxRecDepth 28000
set_option maxHeartbeats 18000000
set_option Elab.async false

abbrev Value := Fin 8
def low (v : Value) := v.val.testBit 0
def middle (v : Value) := low v ^^ v.val.testBit 1
def high (v : Value) := v.val.testBit 2
def seed (v : Value) (c : Bool) :=
  1024*(0x4ec+512*c.toNat)+4*letter (low v)+2*(middle v).toNat+(high v).toNat
def add (v : Value) (c : Bool) (k : Nat) : Value :=
  ⟨(v.val+c.toNat*k)%8,Nat.mod_lt _ (by decide)⟩
def tone (t : Nat) := (0xcccce65b >>> (2*(t%17)))%4
def layer (s : Nat) : Nat → Nat
  | 0 => s
  | t+1 => tick (2^22*tone t+layer s t)%2^22
def east (j r : Int) := HiddenTile.lane false 9 (r-(j+22))
def Clock (x : Row) (j : Int) := ∀t,Strip (frame x t) (j+22) 2 (tone t)
def Live (x : Row) (j : Int) (v : Value) (c : Bool) :=
  Clock x j ∧ Strip x j 22 (seed v c)
def board (v : Value) (c : Bool) : Row := fun i =>
  if i<0 then false else if i<22 then (seed v c).testBit i.toNat else east 0 i

theorem table : ∀v : Value,∀c : Bool,
    seed v c<2^22 ∧ (seed v c).testBit 0=high v ∧ (seed v c).testBit 1=middle v ∧
    (seed v c >>> 2)%256=letter (low v) ∧ (seed v c).testBit 19=c ∧
    layer (seed v c) 544=seed (add v c 1) c := by
  decide +kernel

theorem clockBits : ∀t : Fin 17,∀r : Fin 2,
    (HiddenTile.clock false (9+t.val)).testBit r.val=(tone t.val).testBit r.val := by
  decide +kernel

variable {x : Row} {j : Int} {v : Value} {c : Bool}

theorem field (h : ∀r,j+22≤r → x r=east j r) (t : Nat) (r : Int) (l : j+22≤r) :
    frame x t r=HiddenTile.lane false (9+t) (r-(j+22)) := by
  induction t generalizing r with
  | zero => rw [Ruler.origin,h _ l,east]
  | succ t ih =>
    have g (i : Int) (u : Nat) :
        frame (HiddenTile.braid (fun _ => false) 0) u i=HiddenTile.lane false u i := by
      rw [HiddenTile.idle];rfl
    rw [HiddenTile.advance,ih _ l,ih _ (by omega),ih _ (by omega),←Nat.add_assoc,
      ←g _ (9+t+1),HiddenTile.advance,g,g,g]
    congr 2 <;> omega

theorem active (h : ∀r,j+22≤r → x r=east j r) : Clock x j := by
  intro t r l
  rw [field h _ _ (by omega),show j+22+↑r-(j+22)=↑r by omega,HiddenTile.lane,
    show (↑r%26:Int).toNat=r by omega]
  have z := clockBits ⟨t%17,by omega⟩ ⟨r,l⟩
  simp only [HiddenTile.clock,tone,Nat.mod_mod,show (9+t%17)%17=(9+t)%17 by omega] at z
  exact z

theorem start (v : Value) (c : Bool) : Live (board v c) 0 v c := by
  constructor
  · apply active
    intro r l
    rw [board,if_neg (by omega),if_neg (by omega)]
  intro r l
  rw [board,if_neg (by omega),if_pos (by omega),show ((0:Int)+↑r).toNat=r by omega]

end Rule30.TrackSpool.Spindle.Revisit.Byte
