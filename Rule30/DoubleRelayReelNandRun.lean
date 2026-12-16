import Rule30.DoubleRelayReelNand

/-!
The three possible middle codes are returned to a pair by a second
operation. The newly written NAND is itself the selector on the next
round. Its other input is the previous selector, copied to site seven.
-/
namespace Rule30.DoubleRelay.Reel.Nand
open Packet Routing Routing.Op Diagonal.Packets.Spatial
open Plan.Packed (join)
set_option Elab.async false

def second (bits cut : Nat) : Op := ⟨15,26,bits,cut⟩

structure Key where
  bits : Nat
  cut : Nat
  act : Pair → Pair
  safe : (second bits cut).Safe
  test : ∀ p, Check 30 (join 1 26 bits (middle p)) 15 8 (row (act p)) 8

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private theorem table (p : Pair) :
    Check 30 (join 1 26 771637 (middle p)) 15 8 (row (update p)) 8 := by
  obtain ⟨a,b⟩ := p
  unfold Check
  decide +revert +kernel

def nand : Key := ⟨771637,13,update,by constructor <;> decide +kernel,table⟩
def Key.pre (k : Key) (y : Row) := load ((second k.bits k.cut).load y)
def frame (x : Row) (k : Nat) : Row := visit 26 12 x k

variable {x y : Row} {p : Pair} {u : Key}

theorem Key.preserve (k : Key) {m : Nat} (h : Pins x m y) :
    Pins (k.pre x) (38+m) (k.pre y) := by
  rw [show 38+m=12+(26+m) by omega]
  exact keep (Routing.Op.preserve k.safe h)

theorem Key.send (k : Key) (l : LeftEq x (k.pre y)) (d : packet x p) :
    LeftEq (frame x 1) y ∧ packet (frame x 1) (k.act p) := by
  let o := second k.bits k.cut
  have a : LeftEq x (load (o.load y)) := l
  have b : o.Present (first x) ∧ LeftEq (o.turn (first x)) y :=
    readied k.safe (sent a d)
  have r : frame x 1=o.turn (first x) := by
    funext i
    change run x 26 (i-12*(1:Int))=run (fun j => run x 11 (j-1)) 15 (i+15-26)
    rw [Recurrent.translate,← run_add]
    congr 1
    omega
  rw [r]
  refine ⟨b.2,?_⟩
  have c : Has (first x) (-26) 26 k.bits := b.1
  have e := checked (c.append (merged a d)) (k.test p) (by decide)
  intro i hi
  rw [e i hi]
  change run (first x) 15 (-26+15+i)=run (first x) 15 (0+i+15-26)
  congr 1
  omega

def stock : Stock := ⟨38,by decide,nand.pre,nand.preserve⟩

def states (p : Pair) : Nat → Pair
  | 0 => p
  | k+1 => update (states p k)

def seed (p : Pair) (r : Row) : Row := fun i =>
  if i<0 then stock.tape i else if i<8 then (row p).testBit i.toNat else r i

structure Live (x : Row) (p : Pair) : Prop where
  west : LeftEq x stock.tape
  data : packet x p

theorem start (p : Pair) (r : Row) : Live (seed p r) p := by
  refine ⟨fun i hi => if_pos hi,?_⟩
  intro i hi
  rw [seed,if_neg (by omega),if_pos (by omega)]
  simp

theorem Live.instruction (h : Live x p) : LeftEq x (nand.pre stock.tape) :=
  h.west.trans stock.fixed

theorem Live.next (h : Live x p) : Live (frame x 1) (update p) :=
  ⟨(nand.send h.instruction h.data).1,(nand.send h.instruction h.data).2⟩

theorem Live.again (h : Live x p) (k : Nat) : Live (frame x k) (states p k) := by
  induction k with
  | zero => rwa [frame,visit_zero,states]
  | succ k ih =>
    rw [frame,visit_add,states]
    exact ih.next

theorem Live.report (h : Live x p) (k : Nat) :
    (run x (26*k) (3-12*(k:Int)),run x (26*k) (7-12*(k:Int)))=states p k :=
  (h.again k).data.read

theorem Live.feedback (h : Live x p) (k : Nat) :
    let a := run x (26*k) (3-12*(k:Int))
    let b := run x (26*k) (7-12*(k:Int))
    (run x (26*(k+1)) (3-12*((k+1:Nat):Int)),
      run x (26*(k+1)) (7-12*((k+1:Nat):Int)))=(!(a && b),a) := by
  change read (frame x (k+1))=update (read (frame x k))
  rw [(h.again _).data.read,(h.again _).data.read,states]

theorem Live.selected (h : Live x p) (k : Nat) :
    let z := frame x k
    Four.read (offset (first z) (-12)) =
      if z 3 then Four.update (Four.read (offset z (-8)))
      else (Four.phase false (z 7)).struck.value := by
  have z := h.again k
  have e : frame x k 7=(states p k).2 := congrArg Prod.snd z.data.read
  dsimp only
  rw [e]
  exact selection (y:=(second nand.bits nand.cut).load stock.tape) z.instruction z.data

theorem Live.periodic (h : Live x p) : Repeats x (-39) (2^52) := by
  apply Stock.period stock (t:=26) (by decide) h.west
  intro i hi
  have e := h.next.west i hi
  change run x 26 (i+26-38)=stock.tape i
  change run x 26 (i-12*(1:Int))=stock.tape i at e
  rwa [show i+26-38=i-12*(1:Int) by omega]

theorem forever (p : Pair) (r : Row) (k : Nat) :
    read (frame (seed p r) k)=states p k :=
  ((start p r).again k).data.read

end Rule30.DoubleRelay.Reel.Nand
