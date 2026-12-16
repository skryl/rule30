import Rule30.QueueDialChoirCross

/-! The veto bit is the rightmost distinction from a real opposite head with the same tail. That opposite parse and its shorter wait occur earlier on the same orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base)
open Flare.Focus.Path (live)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
open Binary (age parse Move elapsed)
open QueueVeto.Compare (Pairs)
open ForwardLoom.Bobbin.Fifo
open QueueVeto.Clash (flatten decode)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "sameBits" => QueueVeto.Compare.same
set_option maxRecDepth 12000
set_option maxHeartbeats 65000

open Flare.Mill (slide slideRun)


variable (u : Pairs)

def laneClock (u : Pairs) := runner u (lane u 34)
def twinDate (u : Pairs) (v : Word) := lane u 34+pace u*age (Weft.index u) (false::v)
def twinRow (u : Pairs) (v : Word) := frame (row u) (twinDate u v)

private theorem boardOf (q : Seal.Layout) : q.runner.x=q.board := rfl
private theorem speedOf (p : CTS.Program) (w : Word) (v : Pairs) (n h : Nat) :
    (Lead.layout p w v n h).runner.P=Seal.period p w := rfl

private theorem earlierRow (v : Word) :
    let s := age (Weft.index u) (false::v)
    let e := age 0 (Lace.Mark.input u)
    e≤s ∧ (laneClock u).row (s-e)=twinRow u v := by
  intro s e
  have a : e≤s :=
    Nat.le_trans (Weft.startBound u) (Nat.le_mul_of_pos_right _ (by omega))
  refine ⟨a,?_⟩
  rw [laneClock,runner,reader,beginAt,speed,path]
  have p : (layout u).runner.P=period u := speedOf bob (bundle u) u (cycles u) 0
  rw [boardOf,p,show age 0 (Lace.Mark.input u)+(s-e)=s from Nat.add_sub_of_le a,twinRow,installed]
  rfl

private theorem times (k : Nat) (v : Word) :
    age k (true::v)=age k (false::v)+2^(k+1) := by
  rw [age,age,Nat.pow_succ,←Nat.mul_add,Binary.body,Binary.body]
  congr 1
  simp [Bool.toNat]
  omega

theorem alternative (h : sameBits u=true) (v : Word) (b : Weft.tape u (Weft.index u)=true::v) :
    twinDate u v+2*unit u=moment u 34 ∧
    parse (laneClock u) (raw bob).length (twinRow u v) (Weft.index u) (false::v)=true ∧
    (∀d,Move (laneClock u) (shape bob) (twinRow u v) d ↔ d=2^Weft.index u*3) ∧
    Rightmost (frame (row u) (moment u 34)) (twinRow u v) (address u) := by
  have f := (start u 34 h).1
  have a : twinDate u v+2*unit u=moment u 34 := by
    rw [←f,visit,b,times,twinDate,unit,Nat.pow_succ,Nat.mul_add,←Nat.mul_assoc (pace u),
      Nat.add_assoc,Nat.mul_comm 2]
  have l : live bob (Lace.Mark.input u) (Weft.index u+1) := Lace.Mark.active u
  have g : live bob (Lace.Mark.input u) (Weft.index u) := fun i d => l i (Nat.lt_succ_of_lt d)
  obtain ⟨_,x,y⟩ := Binary.reaches (c:=laneClock u) rfl g
  change _=age (Weft.index u) (Weft.tape u (Weft.index u)) at x
  change (Weft.tape u (Weft.index u)).length≤_ at y
  rw [b] at x y
  obtain ⟨o,w⟩ := earlierRow u v
  have r : (laneClock u).E+
      (age (Weft.index u) (false::v)-age 0 (Lace.Mark.input u))=age (Weft.index u) (false::v) :=
    Nat.add_sub_of_le o
  refine ⟨a,?_,?_,?_⟩
  · rw [←w]
    exact (Binary.parsed _ r y ..).mpr ⟨rfl,rfl⟩
  · intro d
    have z : Binary.Loaded (laneClock u) bob := ready u _ (small u 34)
    rw [←w,Binary.rawMove _ z r y]
    simp [Binary.cost,Binary.pop,Binary.emit,production,Binary.body]
  have z := Binary.contrast _ x r
  rw [w] at z
  have a' : (laneClock u).row (elapsed bob (Lace.Mark.input u) (Weft.index u))=
      frame (row u) (moment u 34) := by rw [laneClock,view _ _ _ g,f]
  have b' : (laneClock u).tap (Weft.index u+1)=address u := rank u _
  rw [a',b'] at z
  exact z

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Choir
