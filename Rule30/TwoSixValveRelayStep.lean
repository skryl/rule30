import Rule30.TwoSixValveRelayFlow

/-!
The same instruction controller exposes a single physical contact
during each operation. On either setting the successor is a legal
live record with the original program, ready for the next instruction.
-/
namespace Rule30.Two.Six.Valve.Relay
open Ray (Table)
open Ray.Field (Board)
open Log (Loaded Entry Holds labels address raw)

variable {m : Nat}

def connect (c : Plan m) (u : Board) :=
  let r := c.pick u
  let t := continueAt u c.address c.elapsed (Log.target 6) 6
  let b := Log.send t (Ray.ROM.length m) (List.replicate r.1.val 6)
  stage b (Ray.ROM.length m) r.2 (c.count-c.width) (c.width-1)

def station (s : Board) := connect (plan s (Log.arity s)) (signal s (Log.arity s))

def step (s : Board) (e : Bool) := (station s).run e

def adjust (z : Entry m) (e : Bool) : Entry m := (z.1,modify e z.2)
def next (p : Table m) (z : Entry m) (e : Bool) := adjust (Finite.step p z) e

structure Live (s : Board) (p : Table m) (z : Entry m) : Prop where
  ready : Loaded s p z
  head : Head s

variable {s : Board} {p : Table m} {z : Entry m}

theorem valid (g : Log.valid z) (e : Bool) : Log.valid (adjust z e) := by
  have a : ∀ xs : List Nat, (modify e xs).length=xs.length := by
    intro xs;cases xs <;> rfl
  exact ⟨by simp only [adjust,a];exact g.1,affects g.2⟩

theorem positive (h : Holds s (Ray.ROM.length m) (w++raw z))
    (g : Log.valid z) (q : Ray.Label m) :
    10≤address (Ray.ROM.length m) ((w++labels z.1)++z.2++labels q).length := by
  have x : 3≤Ray.ROM.span m := by unfold Ray.ROM.span;omega
  have y := Nat.mul_le_mul_right (m+1) x
  have u := g.1
  have _ := h.good
  simp only [address,Ray.ROM.length,labels,List.length_append,List.length_replicate]
  omega

theorem placement (h : Live s p z) {w : List Nat}
    (a : Holds s (Ray.ROM.length m) (w++raw z)) :
    let q := select z.1 (data z.2 0) (p z.1)
    let t := Log.send s (Ray.ROM.length m) (labels q.1)
    station s=stage t (Ray.ROM.length m) q.2 (w++labels z.1).length (z.2.length-1) ∧
      ALU.dispatch s=ALU.flow t (Ray.ROM.length m) q.2 0 (w++labels z.1).length z.2.length := by
  have f := h.ready
  dsimp only
  rw [station,ALU.dispatch,f.arity,connect,ALU.runPlan,Valve.continued f h.head,chosen f h.head]
  simp only [info f,a.limit,raw,List.length_append,←Nat.add_assoc,Nat.add_sub_cancel,
    labels,List.replicate_succ,Log.send_cons,List.length_cons,true_and]

structure Cycle (s : Board) (p : Table m) (z : Entry m) : Prop where
  before : ∃ k, 0<k ∧ (station s).out.row=s.after k
  normal : step s false=ALU.dispatch s
  feedback : ∀ e, Live (step s e) p (next p z e) ∧
    ∃ j, 0<j ∧ step s e=((station s).out.input e).after j

theorem cycle (h : Live s p z) : Cycle s p z := by
  obtain ⟨w,l,a⟩ := h.ready.data.old
  have g := h.ready.data.ok
  let q := select z.1 (data z.2 0) (p z.1)
  let t := Log.send s (Ray.ROM.length m) (labels q.1)
  have f := a.sent (Log.label_legal q.1)
  obtain ⟨k,_,_,d⟩ := f.time
  have b : Head t := by unfold t;rw [d];exact h.head.after a.good _
  have x : Holds t (Ray.ROM.length m) ((w++labels z.1)++z.2++labels q.1) := by
    rw [List.append_assoc w]
    exact f.result
  have u := positive a g q.1
  obtain ⟨j,y⟩ := placement h a
  have nz := g.1
  have validStep := g.step p
  have g' := g.2
  have r := h.ready.rom
  change station s=stage t (Ray.ROM.length m) q.2 (w++labels z.1).length (z.2.length-1) at j
  change ALU.dispatch s=ALU.flow t (Ray.ROM.length m) q.2 0 (w++labels z.1).length z.2.length at y
  have dl : Log.closed (w++raw z) := l.more g
  have recast (e : Bool) :
      raw (next p z e)=labels q.1++modify e (sweep q.2 0 z.2) := rfl
  generalize zz : z.2=xs at nz x u j y g' recast
  cases xs with
  | nil => simp at nz
  | cons i xs =>
    simp only [List.length_cons,Nat.add_sub_cancel] at j y
    constructor
    · obtain ⟨n,m,e⟩ := arrival x g' u b q.2
      exact ⟨k+n,by omega,by rw [j,e];unfold t;rw [d,Log.after_add]⟩
    · rw [step,j,y]
      exact usual_flow x g' u b q.2
    intro e
    have done := continued x g' u b q.2 e
    rw [step,j]
    refine ⟨⟨⟨?_,valid validStep e,w++raw z,dl,?_⟩,done.head⟩,done.later⟩
    · intro i p
      exact (done.keep i p).trans ((f.keep i (by unfold address;omega)).trans (r i p))
    have a := done.word
    rw [recast e]
    simpa only [raw,zz,List.append_assoc] using a

end Rule30.Two.Six.Valve.Relay
