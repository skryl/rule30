import Rule30.HiddenTileYewWords

/-! Decode all stored contacts in reverse order from one snapshot.
One adaptive cell per bit suffices. Programs for the addresses and
polarities have the decoded suffix but no earlier input argument. -/
namespace Rule30.HiddenTile.Yew
open Difference.Pivot.Port (Card)
open Fir (view)

def polarity (q : Card) (cs : List Bool) :=
  collect (ground q (true::cs)) (true::cs) (address q cs)
def read (q : Card) (cs : List Bool) (y : Row) :=
  y (address q cs)==polarity q cs
def unpack (q : Card) (y : Row) : Nat → List Bool
  | 0 => []
  | k+1 => let cs := unpack q y k
           read q cs y::cs

variable {x y : Row} {b : Bool} {q : Card} {cs : List Bool} {d k : Nat}

theorem ground.ready (q : Card) (cs : List Bool) : Ready (ground q cs) q cs :=
  fun _ _ _ => rfl

theorem Ready.read (g : Ready x q (b::cs)) :
    Yew.read q cs (collect x (b::cs))=b := by
  cases b
  · have v := ((ground.ready q (true::cs)).distinct g).1.2.1
    exact beq_eq_false_iff_ne.mpr (Ne.symm v)
  have h := (ground.ready q (false::cs))
  have v := (g.distinct h).1.2.1
  have u := ((ground.ready q (true::cs)).distinct h).1.2.1
  exact beq_iff_eq.mpr ((by decide : ∀a b c : Bool,a≠b → c≠b → a=c) _ _ _ v u)

theorem Ready.decode (g : Ready x q cs) : unpack q (collect x cs) cs.length=cs := by
  induction cs generalizing x with
  | nil => rfl
  | cons b cs ih =>
    have e : unpack q (collect x (b::cs)) cs.length=cs := ih g.next
    rw [List.length_cons,unpack,e,g.read]

theorem Ready.rewrite (g : Ready x q (true::cs)) (h : Oak.Strike d k) :
    let y := dock (cancel x d k) (loc cs) false
    unpack q (collect y cs) (cs.length+1)=false::cs := by
  obtain ⟨a,f⟩ := g.changed h
  dsimp only
  rw [unpack,a.decode]
  have e := beq_iff_eq.mp g.read
  have v : collect (dock (cancel x d k) (loc cs) false) cs (address q cs)≠polarity q cs := by
    rw [←e]
    exact Ne.symm f.2.1
  rw [Yew.read,beq_eq_false_iff_ne.mpr v]

end Rule30.HiddenTile.Yew
