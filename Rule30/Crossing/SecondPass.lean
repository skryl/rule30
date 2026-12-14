import Rule30.Crossing.SecondTape

/-!
An arbitrary list of preloads. Every command starts at a physical
sender, writes the same pair of rays twice and produces the next
sender with the complete unread tape intact. The two output bits
have the same encoding as the incoming two controls.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves
open Packet Plan.Packed Routing Strip
open Switch (Pair)

def stage (x : Row) (k : Nat) := atSite (front x (50*k)) (-80*k)
def dest (x : Row) (t : Nat) := atSite (front x t) (-34)
def Ready (x : Row) (s : Pair) (ps : List Pair) :=
  Same x (tape ps) 0 ∧ Switch.bank x s.1 s.2

def send (s : Pair) : List Pair → Pair
  | [] => s
  | p::ps => send (next s p) ps

variable {x : Row} {s p : Pair} {ps : List Pair}

theorem zero (x : Row) : stage x 0 = x := by funext i;simp [stage,atSite,front,run]

theorem step (x : Row) (a b : Bool) (k : Nat) :
    stage x (k+1) = (command a b).turn (stage x k) := by
  rw [stage,Connect.turn_eq,stage,Connect.local_eq,←combine]
  funext i
  rw [atSite,atSite,atSite]
  change front x (50*(k+1)) (-80*↑(k+1)+i) =
    front x (50*k+50) (-80*↑k+(-(80:Int)+i))
  rw [show 50*(k+1)=50*k+50 by omega]
  congr 1;omega

theorem stage_add (x : Row) (k j : Nat) :
    stage x (k+j) = stage (stage x k) j := by
  rw [stage,stage,stage,Connect.local_eq,←combine]
  funext i
  rw [atSite,atSite,atSite,Nat.mul_add]
  congr 1;omega

theorem init (s : Pair) (ps : List Pair) : Ready (seed s ps) s ps := by
  refine ⟨fun _ hi => if_pos hi,?_⟩
  intro i _
  rw [seed,if_neg (by omega),show (0+(i:Int)).toNat=i by omega]

theorem Ready.cells (h : Ready x s ps) : x 0 = s.1 ∧ x 4 = s.2 :=
  ⟨h.2.cells.1,h.2.cells.2.2.2.2.1⟩

theorem Ready.diagnostic (h : Ready x s (p::ps)) (f g : Pair) :
    let r := earlier s p f
    let q := later s r g
    Switch.bank (preload x) p.1 p.2 ∧
    Switch.bank (wrote x f) r.1 r.2 ∧
    Switch.bank (again x f g) q.1 q.2 ∧
    Ready (out x f g) (dispatch r q) ps := by
  obtain ⟨cmd,z⟩ := supply (a:=p.1) (b:=p.2) (ps:=ps) h.1
  have m := both cmd h.2 f g
  exact ⟨loaded cmd,m.1,m.2.1,
    fun i hi => (restored cmd h.2 f g i hi).trans (z i hi),m.2.2⟩

theorem none (x : Row) : out x clean clean = stage x 1 := by
  rw [ordinary x false false,show (1:Nat)=0+1 by decide,step x false false,zero]

theorem first_ordinary (x : Row) : wrote x clean = dest x 15 :=
  Double.unchanged (first x)

theorem second_ordinary (x : Row) : again x clean clean = dest x 23 := by
  change Double.change (second (wrote x clean)) false false = _
  rw [Double.unchanged,first_ordinary,second,dest,Connect.local_eq,←combine];rfl

theorem Ready.pass (h : Ready x s (p::ps)) :
    let r := earlier s p clean
    let q := later s r clean
    Switch.bank (preload x) p.1 p.2 ∧
    Switch.bank (dest x 15) r.1 r.2 ∧
    Switch.bank (dest x 23) q.1 q.2 ∧
    Ready (stage x 1) (next s p) ps := by
  have q := h.diagnostic clean clean
  rw [first_ordinary,second_ordinary,none] at q
  exact q

theorem Ready.through (as : List Pair) (h : Ready x s (as ++ ps)) :
    Ready (stage x as.length) (send s as) ps := by
  induction as generalizing s x with
  | nil => rw [List.length_nil,zero];exact h
  | cons p as ih =>
    rw [List.length_cons,show as.length+1=1+as.length by omega,stage_add]
    exact ih (Ready.pass h).2.2.2

theorem reached (s : Pair) (as ps : List Pair) :
    Ready (stage (seed s (as++ps)) as.length) (send s as) ps :=
  Ready.through as (init _ _)

theorem physical {u v a b : Bool} (h : Ready x (u,v) ((a,b)::ps)) :
    let d := b ^^ u
    let c := (!a) ^^ d
    let e := d ^^ (u && v)
    let t := dispatch (!a,d) (c,e)
    x (-34) = a ∧ x (-30) = b ∧
    run x 15 (-19) = (!a) ∧ run x 15 (-15) = d ∧
    run x 23 (-11) = c ∧ run x 23 (-7) = e ∧
    run x 50 (-30) = t.1 ∧ run x 50 (-26) = t.2 := by
  obtain ⟨p,q,r,z⟩ := h.pass
  have w := z.cells
  simp only [next,earlier,later,clean,Bool.xor_false] at q r w
  exact ⟨p.cells.1,p.cells.2.2.2.2.1,q.cells.1,q.cells.2.2.2.2.1,
    r.cells.1,r.cells.2.2.2.2.1,w.1,w.2⟩

theorem high (h : Ready x s (p::ps)) :
    run x 15 (-15) = (p.2 ^^ s.1) ∧
    run x 23 (-7) = (p.2 ^^ s.1 ^^ (s.1 && s.2)) := by
  have z := physical (u:=s.1) (v:=s.2) (a:=p.1) (b:=p.2) h
  exact ⟨z.2.2.2.1,z.2.2.2.2.2.1⟩

end Rule30.PhaseReader.Memory.Route.Waves
