import Rule30.TransitWestGates

/-!
A complete read, compute and store pass on a live source. Every
instruction restores the blank workspace and all unread pulses remain
ready in the same encoding. The output travels left indefinitely.
-/
namespace Rule30.Transit.West.Gates
open Carrier (Agree ray background)
open Commands (Op Tail)
open Ruler (frame)

def phase (s : Nat) : Fin 4 := ⟨s%4,by omega⟩

def tape (n : Nat) (w : List Instruction) :=
  script w ++ finish (phase (n+7))

def station (n : Nat) (w : List Instruction) : Row :=
  fun j => if j≤0 then Commands.program (tape n w) n j else false

def machine (x : Row) (d : Int) (n : Nat) (far : Bool) (w : List Instruction) :=
  load x d 15 n far (station n w)

def width (n : Nat) (w : List Instruction) := 28*(2*n+16*w.length+7)
def done (n : Nat) (w : List Instruction) := n+16*w.length+7

variable {x data : Row} {d : Int} {n : Nat} {far : Bool}
  {w u v : List Instruction} {b : Bool}

theorem initial (h : Common x data d n) (ok : Admitted data d n far) :
    Ready (ray (machine x d n far w data) n) (tape n w) n (acc (read data d n far)) := by
  obtain ⟨l,bit⟩ := loading (r:=15) (goal:=station n w) h ok (by simp [station])
  constructor
  · intro j hj
    exact (l _ (by omega)).trans (if_pos hj)
  intro i hi
  by_cases last : i=14
  · subst i
    exact bit.trans ((show ∀ z : Bool, z=(acc z).testBit 14 by decide) _)
  rw [machine,l _ (by omega),station,if_neg (by omega)]
  have e (z : Bool) (k : Fin 14) : false=(acc z).testBit k.val := by decide +revert
  exact e _ ⟨i,by omega⟩

theorem layout (x : Row) (d : Int) (n : Nat) (far : Bool) (w : List Instruction) (u v : Row) :
    let a := address 15 n far
    let run := machine x d n far w
    (∀ j : Int, j≤-↑(width n w) → run u j=background j) ∧
    (∀ j<a, run u j=run v j) ∧ ∀ t, Supplies (frame (run u) t) a (frame u t) d := by
  refine ⟨fun j hj => ?_,fun j lo => by simp [machine,load,prepare,attach,lo],
    fun t => (supplies _ _ _ _).after t⟩
  have p : Tail (station n w) (n+16*w.length+7) n := by
    intro k hk
    rw [station,if_pos (by omega)]
    exact Commands.tail (tape n w) n k (by rw [tape,List.length_append,length,finish_size];omega)
  apply left p
  · unfold address
    split <;> omega
  unfold width at hj
  omega

theorem checkpoint (h : Common x data d n) (ok : Admitted data d n far) (u v : List Instruction) :
    let z := machine x d n far (u++v) data
    let t := n+16*u.length
    Ready (ray z t) (tape n v) t (acc (result u (read data d n far))) := by
  have r := initial (w:=u++v) h ok
  have e : tape n (u++v)=script u ++ tape n v := by
    simp [tape,script,List.flatMap_append,List.append_assoc]
  rw [e] at r
  have q := r.run
  rw [compute,length,← Carrier.add] at q
  exact q

theorem operands_at (h : Common x data d n) (ok : Admitted data d n far) (u v : List Instruction)
    (a : Bool) (g : Fin 16) :
    let z := machine x d n far (u++(a,g)::v) data
    let t := n+16*u.length+2
    let b := result u (read data d n far)
    Ready (ray z t) (gate g ++ tape n v) t (operands a b) ∧
      ray z t 1=a ∧ ray z t 3= !a ∧ ray z t 15=b := by
  have p := checkpoint h ok u ((a,g)::v)
  dsimp only at p
  have e : tape n ((a,g)::v)=put a ++ (gate g ++ tape n v) := by
    simp [tape,script,List.flatMap_cons,List.append_assoc]
  rw [e] at p
  have q := p.run
  rw [(put_table ..).2,(put_table a false).1,← Carrier.add] at q
  exact ⟨q,q.data.pair⟩

private theorem reduce (t : Nat) : ray background t=ray background (phase t).val := by
  have e (s k : Nat) : ray background (4*k+s)=ray background s := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,Nat.add_comm (4*k),Nat.add_assoc,Carrier.add,Carrier.cycle,ih]
  have q := e (t%4) (t/4)
  rw [Nat.div_add_mod] at q
  exact q

structure Held (z : Row) (t : Nat) (b : Bool) : Prop where
  prior : Agree 14 (ray z t) (ray background t)
  value : ray z t 15=b

theorem output (h : Common x data d n) (ok : Admitted data d n far) (w : List Instruction) :
    Held (machine x d n far w data) (done n w) (result w (read data d n far)) := by
  have p := checkpoint h ok w []
  dsimp only at p
  rw [List.append_nil,show tape n []=finish (phase (n+7))++[] by simp [tape,script]] at p
  have r := p.run
  have eq : phase (n+7) = phase (done n w) := by
    apply Fin.ext
    simp only [phase,done]
    omega
  rw [finish_size,← Carrier.add,eq] at r
  have prior := r.left
  rw [Commands.program] at prior
  refine ⟨?_,(r.data 14 (by decide)).trans (held _ _)⟩
  intro j hj
  by_cases lo : j≤0
  · exact prior j lo
  have v := (r.data (j-1).toNat (by omega)).trans
    (aligned _ _ ⟨(j-1).toNat,by omega⟩)
  simp only [show (↑(j-1).toNat:Int)+1=j by omega] at v
  rw [reduce]
  exact v

theorem Held.hold {z : Row} {t : Nat} (p : Held z t b) (k : Nat) :
    ray z (t+4*k) 15=b := by
  have zero (i : Nat) : ray background i 14=false := by
    rw [reduce]
    exact (show ∀ s : Fin 4, ray background s.val 14=false by decide +kernel) _
  have delta (i : Nat) :
      (ray z (t+i) 15 ^^ ray background (t+i) 15)=(ray z t 15 ^^ ray background t 15) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have low (j : Int) (l : j≤14) : ray z (t+i) j=ray background (t+i) j := by
        rw [Carrier.add,Carrier.add]
        exact p.prior.after i j l
      rw [← Nat.add_assoc,Carrier.advance,Carrier.advance,low _ (by decide),low _ (by decide),
        show (15:Int)-1=14 by decide,zero]
      simpa [localRule,Bool.xor_assoc,Bool.xor_left_comm] using ih
  have e := delta (4*k)
  have cycle : ray background (t+4*k)=ray background t := by
    rw [reduce,reduce t]
    exact congrArg (ray background) (by simp [phase])
  rw [cycle,Bool.xor_left_inj,p.value] at e
  exact e

end Rule30.Transit.West.Gates
