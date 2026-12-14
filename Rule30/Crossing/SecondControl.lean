import Rule30.Crossing.SecondSignal

/-!
One fixed dispatcher uses both actual writes. A left or right output
may be changed at the second visit. Either of the earlier bits may
also be changed. The residual program is restored for all 16 masks.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves
open Packet Plan.Packed Routing Strip
open Switch (Pair)
open Double (change)

/-- p is the first packet and q is the packet eight ticks later. -/
def dispatch (p q : Pair) : Pair :=
  if p.2 then (p.1,!p.1)
  else if p.1 then (!(q.1 && q.2),true)
  else (true,q.1 || !q.2)

private def protectCuts (a d : Bool) : List Bool :=
  if a then
    if d then [true,true,true,true,true,true,true,true,true]
    else [false,true,true,false,true,true,true,true,true,true,false]
  else
    if d then [true,false,true,false,true,true,true,true,true,true,false]
    else [true,false,true,true,true,true,true,true,true,false,false]

private def finalCuts (a d c e : Bool) : List Bool :=
  if !a && !d && c && e then [false,false,true,true,true,true,true,true,true,false,true]
  else if a && !d && c && !e then [true,false,false,true,false,true,true,true,true,true,true]
  else if a && d && !c && !e then [true,false,true,true,false,true,true,true,true,false,true]
  else if a && d && c && !e then [true,false,false,true,true,true,false,true,true,true,true]
  else [true,true,true,true,true,true,true,true,true]

variable {x : Row} {a b d c e u v : Bool}

theorem safe_residual (a d : Bool) : Protected (residual a d) :=
  protects (bs:=protectCuts a d) (by cases a <;> cases d <;> decide)
    (by cases a <;> cases d <;> decide +kernel)

theorem emit (cmd : (residual a d).Present x) (h : Switch.bank x c e) :
    Switch.bank (finish x) (dispatch (a,d) (c,e)).1 (dispatch (a,d) (c,e)).2 :=
  moved cmd h (bs:=finalCuts a d c e)
    (by cases a <;> cases d <;> cases c <;> cases e <;> decide)
    (by cases a <;> cases d <;> cases c <;> cases e <;> decide +kernel)

def earlier (s p f : Pair) : Pair := ((!p.1) ^^ f.1,p.2 ^^ s.1 ^^ f.2)
def later (s r g : Pair) : Pair := (r.1 ^^ r.2 ^^ g.1,r.2 ^^ (s.1 && s.2) ^^ g.2)
def clean : Pair := (false,false)
def next (s p : Pair) :=
  let r := earlier s p clean
  dispatch r (later s r clean)

def wrote (x : Row) (f : Pair) := change (first x) f.1 f.2
def again (x : Row) (f g : Pair) := change (second (wrote x f)) g.1 g.2
def out (x : Row) (f g : Pair) := finish (again x f g)

theorem complete (x : Row) (a b : Bool) :
    gate.turn (first x) = (command a b).turn x := by
  rw [Connect.turn_eq,Connect.turn_eq,first,Connect.local_eq,← combine]
  funext i
  rw [atSite,atSite,atSite]
  change front x 50 (-34+(-(46:Int)+i))=front x 50 (-80+i)
  congr 1;omega

theorem split (x : Row) : gate.turn x = finish (second x) := by
  rw [Connect.turn_eq,finish,second,← combine];rfl

theorem ordinary (x : Row) (a b : Bool) :
    out x clean clean = (command a b).turn x := by
  rw [← complete,split,out,again,wrote]
  simp only [clean,Double.unchanged]

theorem first_edit (cmd : (command a b).Present x) (h : Switch.bank x u v) (f : Pair) :
    let r := earlier (u,v) (a,b) f
    Mark (wrote x f) r.1 r.2 u v :=
  (arrived cmd h).edit f.1 f.2

theorem both (cmd : (command a b).Present x) (h : Switch.bank x u v) (f g : Pair) :
    let r := earlier (u,v) (a,b) f
    let q := later (u,v) r g
    Switch.bank (wrote x f) r.1 r.2 ∧
    Switch.bank (again x f g) q.1 q.2 ∧
    Switch.bank (out x f g) (dispatch r q).1 (dispatch r q).2 := by
  have h1 := first_edit cmd h f
  have h2 := Double.rewrite h1.next g.1 g.2
  have h3 := Op.Present.other h1.present (y:=again x f g)
    (fun i hi => (Double.same _ _ _ i hi).symm)
  exact ⟨h1.packet,h2,emit h3 h2⟩

theorem restored (cmd : (command a b).Present x) (h : Switch.bank x u v) (f g : Pair) :
    Same (out x f g) ((command a b).turn x) 0 := by
  have r := protectedGate (arrived cmd h).1 (Double.same _ f.1 f.2)
  have p := safe_residual _ _ (first_edit cmd h f).present (Double.same _ g.1 g.2)
  rw [Connect.turn_eq,Connect.turn_eq] at p
  rw [← complete,split]
  rw [split,split] at r
  intro i hi
  exact (p i hi).symm.trans (r i hi).symm

end Rule30.PhaseReader.Memory.Route.Waves
