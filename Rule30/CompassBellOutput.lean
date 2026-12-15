import Rule30.CompassBellOrbit

/-!
The output can be read from a single ordinary row by measuring the
two physical edges. No absolute position or elapsed time enters this
decoder. Its premise identifies a genuine launch interval.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Bell
open Pulse (Word)
open Plan (Target)
open CTS (Config initial next)
open Ruler (frame)

def decode (W : Nat) : Target × Nat × Word :=
  let j := Span.position W 32/6
  let n := Span.content W 32
  let p := decoder (endData n).2
  (p,(phase p j).val,read j n)

theorem sameRow {x : Row} {t w : Nat} (h : Beam.Width (run x t) w) :
    Beam.Width (frame x t) w := by
  obtain ⟨l,r,f,g,u⟩ := h
  refine ⟨l-↑t,r-↑t,⟨?_,?_⟩,⟨?_,?_⟩,by omega⟩
  · rw [frame,Int.sub_add_cancel];exact f.1
  · intro i a;exact f.2 _ (by omega)
  · rw [Beam.copy,frame,frame,Int.sub_add_cancel,show r-↑t+143+↑t=r+143 by omega]
    exact g.1
  intro i a
  rw [Beam.copy,frame,frame,show i+143+↑t=i+↑t+143 by omega]
  exact g.2 _ (by omega)

theorem aligned {p : Target} {c : Config p.prog} {x : Row}
    (h : State p (program p) c x) {t W : Nat} (d : t<32) (g : Beam.Width (frame x t) W) :
    decode W=(p,c.phase.val,c.tape) := by
  obtain ⟨j,a,rfl⟩ := h
  let s := launch p (program p) j c.tape
  have f : State p (program p) c (row p (program p) j c.tape) := ⟨j,a,rfl⟩
  have b : Span.covers (row p (program p) j c.tape) (64*s+2) :=
    fun _ l => (Beam.edge s).2 _ (by omega)
  have e := readout f b
  have y : decode (64*s)=(p,c.phase.val,c.tape) := by
    rw [snapshot,measure p _ _ _ b] at e
    exact e
  rw [Beam.only g (sameRow (Beam.width s t))]
  have u := Span.stable (s:=s) d
  rw [←Nat.mul_assoc,show 2*32=64 from rfl] at u
  unfold decode Span.content Span.position at y ⊢
  rw [show 2*32=64 from rfl,u]
  exact y

theorem onPulse (p : Target) (w : Word) (i : Nat) {W : Nat}
    (g : Beam.Width (run (input p w) (clock (radius p w) (input p w) i+1)) W) :
    let c := iterateSource next (initial p.prog w) i
    decode W=(p,c.phase.val,c.tape) := by
  have f := sameRow g
  rw [Ruler.add] at f
  exact aligned (invariant p w i) (by decide : 1<32) f

end Rule30.Rotor.Front.Pair.Compass.Bell
