import Rule30.HiddenTileTraversal
import Rule30.PentaSlantSource

/-! Until the incoming pulse passes the first piece, each slot’s
western 8226 rays follow
a 17-phase clock determined by one bit. Both possible slots have
the same bottom two rays, sealing off the west. -/
namespace Rule30.Penta.Slant
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Balance HiddenTile.Pace
set_option Elab.async false

def steel (b : Bool) := (payload [b]).tail
def plate (b : Bool) (t : Nat) := image ((t+3)%17) (steel b)

theorem split (b : Bool) : payload [b]=Piece.short::steel b := by cases b <;> rfl
theorem measure (b : Bool) : Pace.width (steel b)=8226 ∧ (3+Pace.offset (steel b))%17=0 := by
  have h := spanOf [b]
  rw [split,Pace.width,Pace.offset,span,Pace.phase,show [b].length=1 by rfl] at h
  omega

def laneAt (k : Nat) (u v : Word) :=
  position k (u.length+1+v.length) (u.length+1)
def site (k : Nat) (u v : Word) (t : Nat) := laneAt k u v + (t : Int)
def slot (k : Nat) (u : Word) (b : Bool) (v : Word) := (code k).row (u++b::v)

theorem coldAt (k : Nat) (u : Word) (b : Bool) (v : Word) (t : Nat) (l : t<crossing u+48) :
    Cold (Ruler.frame (raw k (u++b::v)) t) (laneAt k u v+8226) ((t+3)%17)
      (steel b++(payload v++rest k)) := by
  have h := beginPath k u (b::v)
  rw [show payload (b::v)=payload [b]++payload v from payload_append [b] v,List.append_assoc] at h
  rw [split,show payload u++((Piece.short::steel b)++(payload v++rest k))=
      (payload u++[Piece.short])++(steel b++(payload v++rest k)) by
      simp [List.append_assoc]] at h
  obtain ⟨j,p,r,e,z,_,f⟩ := h.slice t (by
    rw [ticks_append,←Nat.add_assoc,duration_of,show ticks [Piece.short]=48 by rfl]
    exact l)
  rw [width_append,(spanOf u).1,show Pace.width [Piece.short]=54 by rfl,
    List.length_append,List.length_cons] at z
  rw [offset_append,show Pace.offset [Piece.short]=3 by rfl] at f
  have g := (spanOf u).2
  rw [show laneAt k u v+8226=j-↑(Pace.width r) by
    unfold laneAt position
    rw [show u.length+1+v.length=u.length+(v.length+1) by omega];omega]
  exact e.endOf.phase_eq (by omega)

theorem sample (k : Nat) (u : Word) (b : Bool) (v : Word) (t : Nat) (l : t<crossing u+48) :
    Strip (run (slot k u b v) t) (site k u v t) 8226 (plate b t) := by
  have h := strip (coldAt k u b v t l)
  rw [(measure b).1,show laneAt k u v+8226-↑(8226:Nat)=laneAt k u v by omega] at h
  intro i hi
  rw [site,show laneAt k u v+↑t+↑i=laneAt k u v+↑i+↑t by omega,←Ruler.frame,
    slot,encoded,upper _ _ _ _ (by
      unfold laneAt position launch
      rw [List.length_append,List.length_cons,
        show u.length+1+v.length=u.length+(v.length+1) by omega]
      omega)]
  exact h i hi

theorem bottomPair {x : Row} {j : Int} {p : Nat} {bs r : List Piece}
    (h : Cold x j p (bs++r)) (l : bs≠[]) :
    Strip x (j-↑(Pace.width bs)) 2 (clock false (p+offset bs)%4) := by
  induction bs generalizing j p with
  | nil => contradiction
  | cons b bs ih =>
    rw [List.cons_append,Cold] at h
    rw [Pace.width,offset,←Nat.add_assoc,
      show j-↑(span b+Pace.width bs)=j-↑(span b)-↑(Pace.width bs) by omega]
    by_cases z : bs=[]
    · rw [z,Pace.width,offset,Nat.add_zero,Int.natCast_zero,Int.sub_zero]
      exact piecePair h.1
    exact ih h.2 z

theorem quiet (k : Nat) (u : Word) (b : Bool) (v : Word) (t : Nat) (l : t<crossing u+48) :
    Strip (Ruler.frame (slot k u b v) t) (laneAt k u v) 2 (clock false t%4) := by
  have d := measure b
  have e := d.1
  have h := bottomPair (coldAt k u b v t l) (by
    intro z
    rw [z,Pace.width] at e
    contradiction)
  rw [e,show laneAt k u v+8226-↑(8226:Nat)=laneAt k u v by omega,
    show clock false ((t+3)%17+offset (steel b))=clock false t by
      rw [clock,clock,show ((t+3)%17+offset (steel b))%17=t%17 by omega]] at h
  intro i hi
  rw [slot,encoded,upper _ _ _ _ (by
    unfold laneAt position launch
    rw [List.length_append,List.length_cons,
      show u.length+1+v.length=u.length+(v.length+1) by omega]
    omega)]
  exact h i hi

end Rule30.Penta.Slant
