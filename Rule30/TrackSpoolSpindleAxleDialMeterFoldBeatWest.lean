import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardSignal
import Rule30.TransitWestMachine

/-!
Issue a western program with a genuine generated accumulator.
Only the half-line through address 15 is specified at delivery.
No earlier inputs to the calculation need be repeated on the tape.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Rule30.Transit.West
open Carrier (ray)
set_option maxRecDepth 6600
set_option maxHeartbeats 2400000

abbrev Script := List Gates.Instruction

def Loaded (x : Row) (n : Nat) (w : Script) (b : Bool) :=
  Gates.Ready (ray x n) (Gates.tape n w) n (Gates.acc b)

variable {x : Row} {n : Nat} {w : Script} {b : Bool}

theorem ready (l : ∀i,i<15 → ray x n i=Gates.station n w i)
    (d : ray x n 15=b) : Loaded x n w b := by
  refine ⟨fun j u=>(l _ (by omega)).trans (if_pos u),?_⟩
  intro i h
  by_cases k : i=14
  · subst i;exact d.trans ((by decide : ∀v:Bool,v=(Gates.acc v).testBit 14) b)
  rw [l _ (by omega),Gates.station,if_neg (by omega)]
  exact (by decide +kernel : ∀v:Bool,∀j:Fin 14,false=(Gates.acc v).testBit j.val) b ⟨i,by omega⟩

theorem Loaded.sample (h : Loaded x n w b) : ray x n 15=b := h.data.value

theorem Loaded.cut (h : Loaded x n w b) (u v : Script) (e : w=u++v) :
    Gates.Ready (ray x (n+16*u.length)) (Gates.tape n v) (n+16*u.length)
      (Gates.acc (Gates.result u b)) := by
  have q : Gates.tape n w=Gates.script u ++ Gates.tape n v := by
    simp [e,Gates.tape,Gates.script,List.flatMap_append,List.append_assoc]
  rw [Loaded,q] at h
  have r := h.run
  rwa [Gates.compute,Gates.length,←Carrier.add] at r

theorem Loaded.operands (h : Loaded x n w b) (u v : Script) (a : Bool) (g : Fin 16)
    (e : w=u++(a,g)::v) :
    let y := ray x (n+16*u.length+2)
    y 1=a ∧ y 3=(!a) ∧ y 15=Gates.result u b := by
  have p := h.cut u _ e
  have q : Gates.tape n ((a,g)::v)=Gates.put a ++ (Gates.gate g ++ Gates.tape n v) := by
    simp [Gates.tape,Gates.script,List.flatMap_cons,List.append_assoc]
  rw [q] at p
  have r := p.run
  rw [(Gates.put_table ..).2,(Gates.put_table a false).1,←Carrier.add] at r
  exact r.data.pair

theorem reduce (t : Nat) : ray Carrier.background t=ray Carrier.background (Gates.phase t).val := by
  have e (s k : Nat) : ray Carrier.background (4*k+s)=ray Carrier.background s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,Nat.add_comm (4*k),Nat.add_assoc,Carrier.add,Carrier.cycle,ih]
  have q := e (t%4) (t/4)
  rw [Nat.div_add_mod] at q
  exact q

theorem Loaded.held (h : Loaded x n w b) :
    Gates.Held x (Gates.done n w) (Gates.result w b) := by
  have p := h.cut w [] (by simp)
  rw [show Gates.tape n []=Gates.finish (Gates.phase (n+7))++[] by
       simp [Gates.tape,Gates.script]] at p
  have r := p.run
  have eq : Gates.phase (n+7)=Gates.phase (Gates.done n w) := by
    apply Fin.ext
    simp only [Gates.phase,Gates.done];omega
  rw [Gates.finish_size,←Carrier.add,eq] at r
  have prior := r.left
  rw [Commands.program] at prior
  refine ⟨?_,(r.data 14 (by decide)).trans (Gates.held _ _)⟩
  intro j hj
  by_cases lo : j≤0
  · exact prior j lo
  have v := (r.data (j-1).toNat (by omega)).trans
    (Gates.aligned _ _ ⟨(j-1).toNat,by omega⟩)
  simp only [show (↑(j-1).toNat:Int)+1=j by omega] at v
  rw [reduce]
  exact v

theorem rewind {x : Row} {u n k : Nat} (h : Commands.Tail (ray x u) k (n+u)) :
    Commands.Tail x (k+u) n := by
  induction u generalizing x n with
  | zero => rwa [show ray x 0=x by funext i;simp [ray,Rule30.run]] at h
  | succ u ih =>
    rw [show u+1=1+u by omega,Carrier.add,show n+(1+u)=n+1+u by omega] at h
    exact Commands.restore (ih h)

theorem Loaded.tail (h : Loaded x n w b) (i : Int)
    (l : i≤ -(↑(Gates.width n w):Int)) : x i=Carrier.background i := by
  have p : Commands.Tail (ray x n) (n+16*w.length+7) (0+n) := by
    intro j u
    rw [h.left _ (by omega),Nat.zero_add]
    exact Commands.tail (Gates.tape n w) n j
      (by rw [Gates.tape,List.length_append,Gates.length,Gates.finish_size];omega)
  have q := rewind p (-i).toNat (by unfold Gates.width at l;omega)
  simp only [Commands.edge,ray,Rule30.run,Int.natCast_zero,Int.sub_zero,
    show -(↑(-i).toNat:Int)=i by omega] at q
  exact q

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
