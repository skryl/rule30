import Rule30.TwoSixValveSquareRegister

/-!
A legal counterfactual continuation from the physical branch cell.
The first request protects that cell, so it never has to be supplied
as data for any of the repair writes.
-/
namespace Rule30.Two.Six.Valve.Square
open Ray.Field (Board Calibrated)
open Ray (Table)
open Track (Machine Line Listen)
open Dual (Encodes offset)
open Dual.Pulse (index altered command)
variable {m : Nat}

def axis (p : Table m) (v : Machine m) := Ray.selects (p v.pc)

def revised (p : Table (count m)) (v : Machine (count m)) (c : Ray.State m) (r : Nat) :=
  setReg c (axis p v) r

structure Restored (s : Board) (p : Table (count m)) (v : Machine (count m))
    (z : Line) (d : Nat) (c : Ray.State m) (r : Nat) (q : Machine (count m)) : Prop where
  edge : Edge (s.after v.port.now) (changed s p v z d) (index p v)
  repair : Recover (changed s p v z d) v.first (span (axis p v))
    (start (config (revised p v c r))) q
  data : Encodes (changed s p v z d) q (start (config (revised p v c r)))
  room : 2*d+index p v<v.port.width
  pos : q.pc=v.pc
  first : q.first=v.first

variable {s : Board} {v q y : Machine (count m)} {p : Table (count m)} {c : Ray.State m}
variable {z u : Line} {d r : Nat}

theorem repair_pair {a : Log.Entry (count m)} (h : Calibrated s) (b : Head s)
    (pc : v.pc=ready c.pc) (f : Encodes s v a)
    (low : Pair (s.after v.port.now) (offset v) c.x c.y)
    (l : Listen s v.port z) (t : 2*d+index p v<v.port.width)
    (x : reg c (axis p v)=0 ↔ 0<r) :
    ∃ q, Restored s p v z d c r q := by
  have e := edge h b f l (index_lower v p) t
  obtain ⟨w,m0,j⟩ := f.record
  have a0 : Log.address (Ray.ROM.length (count m)) w.length≤index p v := by
    rw [index,offset,j];omega
  have k := pin low e x
  rw [offset,j] at k
  have t0 : span (axis p v)≤3 := by unfold span;split <;> decide
  obtain ⟨q,i,y⟩ := resume e.good (e.prefix m0.tape a0)
    (valid (config (revised p v c r))) t0 k
  rw [←j] at i
  refine ⟨q,e,i,y,t,?_,?_⟩
  · rw [y.pc,pc,start,config,revised,setReg]
    split <;> rfl
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := i
  rfl

theorem repair (h : Calibrated s) (b : Head s) (g : Represents s v c)
    (l : Listen s v.port z) (t : 2*d+index p v<v.port.width)
    (x : reg c (axis p v)=0 ↔ 0<r) :
    ∃ q, Restored s p v z d c r q := by
  obtain ⟨_,f,_⟩ := g.entry
  exact repair_pair h b g.pc f g.low l t x

theorem Restored.unique (e : Restored s p v z d c r q) (f : Restored s p v z d c r y) :
    q=y := e.repair.unique f.repair

theorem Restored.unchanged (e : Restored s p v z d c r q) {j : Nat} (l : j≤index p v) :
    ((changed s p v z d).after q.port.now).read j=(changed s p v z d).read j := by
  apply e.repair.kept e.edge.good
  unfold index offset at l
  unfold span axis
  omega

theorem Restored.receive (h : Calibrated s) (l : Listen s v.port z)
    (e : Restored s p v z d c r q) (y : Listen (changed s p v z d) q.port u) :
    Dual.branch (changed s p v z d) q u p=command (altered s p v z d) p v z := by
  let t := changed s p v z d
  have j : index p q=index p v := by simp only [index,offset,e.pos,e.first]
  have k : index p v<q.port.width+3 := by
    have g := e.data.extent
    rw [←j]
    unfold index;split <;> omega
  have b : index p v<v.port.width+3 := by
    have := e.room
    omega
  have x : Track.raw t u q.port.now (index p q)=
      altered s p v z d v.port.now (z.sites (index p v)) := by
    rw [j,y.raw_eq e.edge.good k,e.unchanged (Nat.le_refl _),Ray.Field.Board.read,
      e.edge.sites _ (Nat.le_refl _),h.stable,l.1.taps h b]
    rfl
  change choose q.pc (p q.pc) (if axis p q then Track.raw t u q.port.now (index p q)
    else !(Track.raw t u q.port.now (index p q)))=_
  rw [x,axis,e.pos]
  rfl

end Rule30.Two.Six.Valve.Square
