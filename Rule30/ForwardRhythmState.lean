import Rule30.ForwardRhythmWrite

/-!
After each nonempty command, the front holds its next interval
and the marker holds the final rank of the next free digit.
Each append uses the front walker that was free after a read.
-/
namespace Rule30.ForwardRhythm
open Rotor.Front.Pair.Compass
open Queue (data launch phase code)
open Pulse (Word)
open CTS (Program Config)
open ForwardBounce (Desk start coast)
open ForwardSlice (Device device)
open ForwardTandem (item)

inductive Emit (d : Nat) : Word → Desk → Edge → Desk → Edge → Prop
  | done {x z} : Emit d [] x z x z
  | put {x z t y a e b w} : Write d z b x t y →
      Emit d w (coast d x t) y a e → Emit d (b::w) x z a e

structure State where
  front : Desk
  carry : Int
  marker : Edge
  slot : Nat

def Start (d : Nat) (x : Row) (s : State) :=
  let a := start d x
  ∃ t, Prime d a t s.marker.port s.carry s.marker.stored ∧ s.marker.mode=true ∧
    s.front=coast d a t ∧ s.slot=0

def Command (d : Nat) (D : Device) (s t : State) :=
  ∃ e b, Read d s.front s.carry e ∧ e.bit=some b ∧
    Emit d (item D s.slot b) (e.out d) s.marker t.front t.marker ∧
    t.carry=e.clock ∧ t.slot=(s.slot+1)%D.size

structure Live {p : Program} (O n : Nat) (s : State) (c : Config p) : Prop where
  front : Active p O true n c.tape s.front s.carry
  edge : Track p O n c.tape s.marker
  slot : s.slot=c.phase.val
  label : c.phase=phase p (3*n)

variable {p : Program} {O n d : Nat} {w v : Word} {i : Int} {z y r : Edge} {x a b : Desk}
  {s t u : State} {D : Device} {row : Row}

theorem Emit.unique (h : Emit d v x z a y) (g : Emit d v x z b r) : a=b ∧ y=r := by
  induction h generalizing b r with
  | done => cases g;exact ⟨rfl,rfl⟩
  | put h _ ih =>
    cases g with
    | put g k =>
      obtain ⟨rfl,rfl⟩ := h.unique g
      exact ih k

theorem Track.emit (h : Track p O n w z) (f : Active p O true n w x i) (v : Word) :
    ∃ a y, Emit (data p).length v x z a y ∧ Track p O n (w++v) y ∧
      Active p O true n (w++v) a i := by
  induction v generalizing x z w with
  | nil => rw [List.append_nil];exact ⟨_,_,.done,h,f⟩
  | cons b v ih =>
    obtain ⟨t,y,u,j,_,k⟩ := h.write f b
    obtain ⟨a,e,r,m,l⟩ := ih j k
    rw [List.append_assoc] at m l
    exact ⟨_,_,.put u r,m,l⟩

theorem Start.unique (h : Start d row s) (g : Start d row t) : s=t := by
  obtain ⟨_,i,j,k,l⟩ := h
  obtain ⟨_,i',j',k',l'⟩ := g
  obtain ⟨rfl,m,o,e⟩ := i.unique i'
  have f := k.trans k'.symm
  have b := j.trans j'.symm
  have v := l.trans l'.symm
  cases s with
  | mk _ _ s _ =>
    cases t with
    | mk _ _ t _ =>
      cases s
      cases t
      simp_all

theorem Command.unique (h : Command d D s t) (g : Command d D s u) : t=u := by
  obtain ⟨_,_,r,h,i,j,k⟩ := h
  obtain ⟨_,_,r',h',i',j',k'⟩ := g
  obtain rfl := r.unique r'
  obtain rfl := Option.some.inj (h.symm.trans h')
  obtain ⟨f,m⟩ := i.unique i'
  cases t
  cases u
  exact (State.mk.injEq ..).mpr ⟨f,j.trans j'.symm,m,k.trans k'.symm⟩

theorem boot (p : Program) (w : Word) :
    ∃ s, Start (data p).length ((code p).row w) s ∧ Live (launch 0 w) 0 s (CTS.initial p w) := by
  obtain ⟨t,z,i,j,h,f,k,g,_⟩ := prime p w
  let a := start (data p).length ((code p).row w)
  refine ⟨⟨coast (data p).length a t,i,⟨z,true,j⟩,0⟩,⟨t,h,rfl,rfl,rfl⟩,f,⟨k,g⟩,rfl,?_⟩
  exact Fin.ext (by simp [CTS.initial,phase])

end Rule30.ForwardRhythm
