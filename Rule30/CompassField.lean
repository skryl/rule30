import Rule30.CompassEdge

/-!
Two adjacent literal bits select sample, complement, write zero
or write one. The controller does not depend on the input word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
open Ruler
open Motion (Tape)
open Dispatch (makeColumn)

structure Command where
  replace : Bool
  datum : Bool
  deriving DecidableEq

namespace Command

def result (o : Command) (v : Bool) := if o.replace then o.datum else v ^^ o.datum

def high (o : Command) (t : Nat) := side t ^^ o.replace

def low (o : Command) : Nat → Bool
  | 0 => !o.datum
  | t+1 => low o t ^^ (o.high t || edge t)

def header (o : Command) (i : Nat) :=
  if i<655 then stock 0 (-1-i) else if i=655 then !o.replace else !o.datum

def lead (o : Command) (w : Tape) : Nat → Nat → Bool
  | 0 => o.high
  | 1 => o.low
  | i+2 => makeColumn 953 (arm w i) (lead o w (i+1)) (lead o w i)

def tile (o : Command) (w : Tape) (i : Nat) :=
  if i<657 then o.header i else o.lead w (i-657+2) 0

def load (o : Command) (w : Tape) := o.tile (contact false w)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem values (o : Command) : o.low 952=(!o.datum) ∧ o.high 952=o.replace := by
  obtain ⟨_|_,_|_⟩ := o <;> decide +kernel

end Command

def twin (x : Row) := fun j : Int => if j<0 then wire (-1-j).toNat else x j
def Active (o : Command) (w : Tape) (x : Row) := Ready 1 (o.tile w) x

variable {o : Command} {w : Tape} {x : Row}

theorem Active.fresh (h : Active o w x) : Live (twin x) := by
  refine ⟨h.1.copy (fun _ hi => if_neg (by omega)),fun i => ?_⟩
  rw [twin,if_pos (by omega),show (-1-(-1-(i:Int))).toNat=i by omega]

theorem Active.raw (h : Active o w x) :
    x (-656)=(!o.replace) ∧ x (-657)=(!o.datum) :=
  ⟨h.2 655,h.2 656⟩

theorem Active.same (h : Active o w x) (j : Int) (lo : -655≤j) :
    x j=twin x j := by
  rw [twin]
  split
  · have e := h.2 (-1-j).toNat
    rw [show (-1:Int)-↑(-1-j).toNat=j by omega,Command.tile,if_pos (by omega),
        Command.header,if_pos (by omega)] at e
    rw [e,← wire_eq,sample,if_pos (by omega),Wake.tile,
        decide_eq_false (by omega : (-1-j).toNat≠657),Bool.xor_false]
  rfl

theorem Active.high (h : Active o w x) (t : Nat) :
    frame x t (-656)=(frame (twin x) t (-656) ^^ o.replace) := by
  have e := Pulse.unique (j:= -656) (x:=x) (y:=twin x) (fun j hj => h.same j (by omega)) t
  have p : twin x (-656)=true := by
    have u := h.fresh.2 655
    rw [header_eq _ (by decide)] at u
    exact u
  rw [h.raw.1,p] at e
  cases a : frame x t (-656) <;> cases b : frame (twin x) t (-656) <;>
    cases d : o.replace <;> simp [a,b,d] at e ⊢

theorem Active.neighbors (h : Active o w x) (t : Nat) (le : t≤952) :
    frame x t (-656)=o.high t ∧ frame x t (-657)=o.low t := by
  have a (u : Nat) (lt : u≤952) : frame x u (-656)=o.high u := by
    rw [h.high,side_ok h.fresh _ lt,Command.high]
  refine ⟨a t le,?_⟩
  induction t with
  | zero => rw [origin,Command.low,h.raw.2]
  | succ t ih =>
    have m : frame x t (-655)=edge t :=
      (Ruler.same (a:= -655) h.same _ _ (by decide)).trans (edge_ok h.fresh _ (by omega))
    rw [add,tick,ih (by omega),show (-657:Int)+1= -656 by decide,
        show (-657:Int)+2= -655 by decide,m,a _ (by omega),Command.low]

theorem Active.live (h : Active o w x) (i : Int) (lo : 297≤i) :
    run x 950 i=run (twin x) 950 i := by
  have e := Ruler.same (a:= -655) h.same 950 (i-950) (by omega)
  rwa [frame,frame,show i-950+↑(950:Nat)=i by omega] at e

theorem Active.signal (h : Active o w x) : Wake.signal x=Wake.signal (twin x) := by
  rw [Wake.signal,Wake.signal,h.live _ (by decide),h.live 298 (by decide),h.live 299 (by decide)]

theorem Active.table (h : Active o w x) :
    run x 952 295=(!o.datum) ∧ run x 952 296=o.replace ∧
    run x 952 297=(!Wake.signal x) ∧ run x 953 296=o.result (Wake.signal x) := by
  obtain ⟨r,s⟩ := h.neighbors 952 (by decide)
  have q : run x 952 297=(!Wake.signal x) := by
    have z := Ruler.same (a:= -655) h.same 952 (-655) (by decide)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,a,_⟩ := cascade h.fresh.tape
    rw [h.signal]
    exact z.trans a
  have u : run x 952 295=(!o.datum) := s.trans o.values.1
  have v : run x 952 296=o.replace := r.trans o.values.2
  refine ⟨u,v,q,?_⟩
  change (run x 952 295 ^^ (run x 952 296 || run x 952 297))=_
  rw [u,v,q,Command.result]
  cases o.replace <;> cases o.datum <;> cases Wake.signal x <;> decide

end Rule30.Rotor.Front.Pair.Compass.Port.Wake.Write
