import Rule30.Crossing.RewriteTape

/-!
A complete pass. There is one independent pair per round. The high
cell is updated first. Its new value becomes a control for a second
write on the low ray. The NAND result launches the next sender.
-/
namespace Rule30.PhaseReader.Memory.Route.Double
open Packet Plan.Packed Routing Strip
open Switch (Pair)

def next (v : Bool) (p : Pair) :=
  let d := p.2 ^^ v
  nand (p.1 ^^ d) d

def send (v : Bool) : List Pair → Bool
  | [] => v
  | p::ps => send (next v p) ps

def stage (x : Row) (k : Nat) := atSite (front x (70*k)) (-105*k)
def dest (x : Row) (t : Nat) := atSite (front x t) (-59)
def Ready (x : Row) (v : Bool) (ps : List Pair) :=
  Same x (tape ps) 0 ∧ Switch.bank x false v

variable {x : Row} {v a b : Bool} {p : Pair} {ps : List Pair}

theorem zero (x : Row) : stage x 0 = x := by funext i;simp [stage,atSite,front,run]

theorem step (x : Row) (a b : Bool) (k : Nat) :
    stage x (k+1) = (command a b).turn (stage x k) := by
  rw [stage,Connect.turn_eq,stage,Connect.local_eq,←combine]
  funext i
  rw [atSite,atSite,atSite]
  change front x (70*(k+1)) (-105*↑(k+1)+i) =
    front x (70*k+70) (-105*↑k+(-(105:Int)+i))
  rw [show 70*(k+1)=70*k+70 by omega]
  congr 1;omega

theorem stage_add (x : Row) (k j : Nat) :
    stage x (k+j) = stage (stage x k) j := by
  rw [stage,stage,stage,Connect.local_eq,←combine]
  funext i
  rw [atSite,atSite,atSite,Nat.mul_add]
  congr 1;omega

theorem init (v : Bool) (ps : List Pair) : Ready (seed v ps) v ps := by
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i _
  rw [seed,if_neg (by omega),show (0+(i:Int)).toNat=i by omega]

theorem Ready.cells (h : Ready x v ps) : x 0 = false ∧ x 4 = v :=
  ⟨h.2.cells.1,h.2.cells.2.2.2.2.1⟩

theorem Ready.diagnostic (h : Ready x v (p::ps)) (f : Flips) :
    Switch.bank (prep (signal x f)) p.1 p.2 ∧
    Switch.bank (wrote x f) (p.1 ^^ f.low) (high v p.2 f) ∧
    Switch.bank (wroteAgain x f) (low v p.1 p.2 f) (high v p.2 f ^^ f.copy) ∧
    Ready (out x f) (answer v p.1 p.2 f) ps := by
  obtain ⟨c,r⟩ := supply (a:=p.1) (b:=p.2) (ps:=ps) h.1
  have m := both c h.2 f
  exact ⟨prepAt c h.2 f,m.1,m.2,
    fun i hi => (restored c h.2 f i hi).trans (r i hi),emitted c h.2 f⟩

theorem Ready.pass (h : Ready x v (p::ps)) :
    let d := p.2 ^^ v
    Switch.bank (dest x 27) p.1 p.2 ∧
    Switch.bank (dest x 35) p.1 d ∧
    Switch.bank (dest x 43) (p.1 ^^ d) d ∧
    Ready (stage x 1) (next v p) ps := by
  have q := h.diagnostic clean
  have s : prep (signal x clean) = dest x 27 := by rw [none,prep,←combine];rfl
  have w : wrote x clean = dest x 35 := by
    change change (first (signal x clean)) false false = _
    rw [unchanged,none,first,←combine];rfl
  have r : wroteAgain x clean = dest x 43 := by
    change change (second (wrote x clean)) false false = _
    rw [unchanged,w,second,dest,Connect.local_eq,←combine];rfl
  have o : out x clean = stage x 1 := by
    rw [unedited x p.1 p.2,show (1:Nat)=0+1 by decide,step x p.1 p.2,zero]
  rw [s,w,r,o,head] at q
  simpa [next,low,high,received,clean,Switch.payload] using q

theorem Ready.through (as : List Pair) (h : Ready x v (as ++ ps)) :
    Ready (stage x as.length) (send v as) ps := by
  induction as generalizing v x with
  | nil => rw [List.length_nil,zero];exact h
  | cons p as ih =>
    rw [List.length_cons,show as.length+1=1+as.length by omega,stage_add]
    exact ih (Ready.pass h).2.2.2

theorem reached (v : Bool) (as ps : List Pair) :
    Ready (stage (seed v (as++ps)) as.length) (send v as) ps :=
  Ready.through as (init _ _)

theorem ongoing (v : Bool) (ps : List Pair) (k : Nat) :
    Banks.waiting (Banks.shift (stage (seed v ps) ps.length) k)
      (Banks.idle (false,send v ps) k) :=
  Banks.waiting.all (by simpa [Ready,Banks.waiting,tape] using reached v ps []) k

theorem physical (h : Ready x v ((a,b)::ps)) :
    let d := b ^^ v
    let c := a ^^ d
    run x 27 (-32) = a ∧ run x 27 (-28) = b ∧
    run x 35 (-24) = a ∧ run x 35 (-20) = d ∧
    run x 43 (-16) = c ∧ run x 43 (-12) = d ∧
    run x 70 (-31) = nand c d := by
  obtain ⟨p,q,r,s⟩ := h.pass
  exact ⟨p.cells.1,p.cells.2.2.2.2.1,q.cells.1,q.cells.2.2.2.2.1,
    r.cells.1,r.cells.2.2.2.2.1,s.cells.2⟩

theorem again (h : Ready x v ((a,b)::ps)) (f : Flips) :
    let y := wrote x f
    let z := wroteAgain x f
    y 4 = high v b f ∧ z 0 = low v a b f ∧ z 4 = (high v b f ^^ f.copy) ∧
    out x f 4 = nand (z 0) (y 4) ∧ Same (out x f) (tape ps) 0 := by
  obtain ⟨_,j,k,l⟩ := h.diagnostic f
  refine ⟨j.cells.2.2.2.2.1,k.cells.1,k.cells.2.2.2.2.1,?_,l.1⟩
  rw [j.cells.2.2.2.2.1,k.cells.1]
  exact l.cells.2

end Rule30.PhaseReader.Memory.Route.Double
